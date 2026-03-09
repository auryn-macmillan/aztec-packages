// === AUDIT STATUS ===
// internal:    { status: completed, auditors: [Federico], commit: 8b4e1279ef130eeb18bce9ce2a9f0fa39a243697}
// external_1:  { status: not started, auditors: [], commit: }
// external_2:  { status: not started, auditors: [], commit: }
// =====================

#include "honk_recursion_constraint.hpp"
#include "barretenberg/common/assert.hpp"
#include "barretenberg/dsl/acir_format/mock_verifier_inputs.hpp"
#include "barretenberg/dsl/acir_format/utils.hpp"
#include "barretenberg/dsl/acir_format/witness_constant.hpp"
#include "barretenberg/flavor/flavor.hpp"
#include "barretenberg/flavor/ultra_recursive_flavor.hpp"
#include "barretenberg/flavor/ultra_zk_recursive_flavor.hpp"
#include "barretenberg/honk/proof_length.hpp"
#include "barretenberg/honk/proof_system/types/proof.hpp"
#include "barretenberg/stdlib/primitives/circuit_builders/circuit_builders_fwd.hpp"
#include "barretenberg/stdlib/special_public_inputs/special_public_inputs.hpp"
#include "barretenberg/ultra_honk/ultra_verifier.hpp"
#include "recursion_constraint.hpp"

#include <cstddef>

namespace acir_format {

using namespace bb;
using namespace bb::stdlib::recursion::honk;

template <typename Flavor, typename IO>
HonkRecursionConstraintOutput<typename Flavor::CircuitBuilder> create_honk_recursion_constraints(
    typename Flavor::CircuitBuilder& builder, const RecursionConstraint& input)
    requires(IsRecursiveFlavor<Flavor> && IsUltraHonk<typename Flavor::NativeFlavor>)
{
    using Builder = Flavor::CircuitBuilder;
    using field_ct = stdlib::field_t<Builder>;
    using bool_ct = bb::stdlib::bool_t<Builder>;
    using RecursiveVerificationKey = Flavor::VerificationKey;
    using RecursiveVKAndHash = Flavor::VKAndHash;
    using RecursiveVerifier = bb::UltraVerifier_<Flavor, IO>;
    using NativeFlavor = Flavor::NativeFlavor;
    using NativeVerificationKey = NativeFlavor::VerificationKey;

    BB_ASSERT(input.proof_type == HONK || input.proof_type == HONK_ZK || input.proof_type == ROLLUP_HONK ||
                  input.proof_type == ROOT_ROLLUP_HONK,
              "create_honk_recursion_constraints: Only HONK, HONK_ZK, ROLLUP_HONK, ROOT_ROLLUP_HONK proof types are "
              "supported.");
    BB_ASSERT_EQ(input.proof_type == ROLLUP_HONK || input.proof_type == ROOT_ROLLUP_HONK,
                 IO::HasIPA,
                 "create_honk_recursion_constraints: ROLLUP_HONK and ROOT_ROLLUP_HONK must be recursively verified "
                 "using an IO type with HasIPA=true.");

    // Step 1.
    // Construct in-circuit representations of the recursion data
    std::vector<field_ct> vk_fields = fields_from_witnesses(builder, input.key);
    field_ct vk_hash = field_ct::from_witness_index(&builder, input.key_hash);
    std::vector<field_ct> proof_fields =
        fields_from_witnesses(builder, add_public_inputs_to_proof(input.proof, input.public_inputs));
    bool_ct predicate(to_field_ct(input.predicate, builder)); // Constructor enforces predicate = 0 or 1

    // Determine the stdlib IO type for creating mock proofs/VKs (need add_default method)
    using StdlibIO = std::conditional_t<IO::HasIPA,
                                        stdlib::recursion::honk::RollupIO,
                                        stdlib::recursion::honk::DefaultIO<typename NativeFlavor::CircuitBuilder>>;

    // Construct a Honk proof and vk with the correct number of public inputs.
    // If we are in a write vk scenario, the proof and vk are not necessarily valid
    auto [honk_proof_to_be_set,
          honk_vk_to_be_set] = [&]() -> std::pair<HonkProof, std::shared_ptr<NativeVerificationKey>> {
        if (builder.is_write_vk_mode()) {
            return std::make_pair(
                create_mock_honk_proof<NativeFlavor, StdlibIO>(/*acir_public_inputs_size=*/input.public_inputs.size()),
                create_mock_honk_vk<NativeFlavor, StdlibIO>(
                    /*dyadic_size=*/1 << NativeFlavor::VIRTUAL_LOG_N,
                    /*acir_public_inputs_size=*/input.public_inputs.size()));
        }

        return construct_arbitrary_valid_honk_proof_and_vk<NativeFlavor, StdlibIO>(
            /*acir_public_inputs_size=*/input.public_inputs.size());
    }();

    // If the inner circuit being verified has phase barriers, its proof contains additional
    // commitments (one G1 point per phase barrier) that the standard mock proof does not include.
    // These appear in the Oink section between public inputs and witness commitments. We must
    // insert the padding at the correct position so the recursive verifier circuit parses the
    // proof structure correctly (public_inputs | phase_barrier_comms | witness_comms | ...).
    //
    // Additionally, we must set num_phases on the mock VK so that the recursive OinkVerifier
    // executes the correct number of transcript reads in receive_phase_barrier_commitments().
    // Without this, write_vk mode would build a circuit with 0 phase barrier transcript reads
    // (mock VK has num_phases=0), while prove mode would build a circuit with N reads (real VK
    // has num_phases=N), causing a VK/circuit structure mismatch.
    if (honk_proof_to_be_set.size() < proof_fields.size()) {
        constexpr size_t num_frs_per_comm = bb::ProofLength::CodecConstants<NativeFlavor>::num_frs_in_comm;
        const size_t deficit = proof_fields.size() - honk_proof_to_be_set.size();
        BB_ASSERT(deficit % num_frs_per_comm == 0,
                  "Invalid proof-size deficit for phase barrier mock padding: deficit=" +
                      std::to_string(deficit) +
                      " is not divisible by commitment field width=" + std::to_string(num_frs_per_comm));
        const size_t inferred_num_phases = deficit / num_frs_per_comm;

        // Update the mock VK's num_phases so the recursive verifier's transcript structure
        // matches between write_vk and prove modes.
        honk_vk_to_be_set->num_phases = inferred_num_phases;

        // Insertion point: right after all public inputs (ACIR + bb special public inputs)
        const size_t num_pub_inputs = input.public_inputs.size() + StdlibIO::PUBLIC_INPUTS_SIZE;
        std::vector<bb::fr> padding;
        populate_field_elements_for_mock_commitments(padding, inferred_num_phases);
        // If deficit is not an exact multiple of commitment size, pad remaining with zeros
        while (padding.size() < deficit) {
            padding.emplace_back(bb::fr::zero());
        }
        honk_proof_to_be_set.insert(
            honk_proof_to_be_set.begin() + static_cast<ptrdiff_t>(num_pub_inputs),
            padding.begin(),
            padding.end());
    }

    // Step 2.
    if (builder.is_write_vk_mode()) {
        // Set honk vk in builder
        populate_fields(builder, vk_fields, honk_vk_to_be_set->to_field_elements());

        // Set honk proof in builder
        populate_fields(builder, proof_fields, honk_proof_to_be_set);
    }

    // Step 3.
    if (!predicate.is_constant()) {
        // If the predicate is a witness, we conditionally assign a valid vk, proof and vk hash so that verification
        // succeeds. Note: in doing this, we create some new witnesses that are only used in the conditional assignment.
        // It would be optimal to hard-code these values in the selectors, but due to the randomness needed to generate
        // valid ZK proofs, we cannot do that without adding a dependency of the VKs on the witness values. Note that
        // the new witnesses are used only in the recursive verification when the predicate is set to true, so they
        // don't create a soundness issue and can be filled with anything - as long as they contain a valid vk, proof
        // and vk hash
        for (auto [vk_witness, vk_element] : zip_view(vk_fields, honk_vk_to_be_set->to_field_elements())) {
            field_ct valid_vk_witness = field_ct::from_witness(&builder, vk_element);
            valid_vk_witness.unset_free_witness_tag(); // Avoid tooling catching this as a free witness
            vk_witness = field_ct::conditional_assign(predicate, vk_witness, valid_vk_witness);
        }

        for (auto [proof_witness, proof_element] : zip_view(proof_fields, honk_proof_to_be_set)) {
            field_ct valid_proof_witness = field_ct::from_witness(&builder, proof_element);
            valid_proof_witness.unset_free_witness_tag(); // Avoid tooling catching this as a free witness
            proof_witness = field_ct::conditional_assign(predicate, proof_witness, valid_proof_witness);
        }

        field_ct valid_vk_hash = field_ct::from_witness(&builder, honk_vk_to_be_set->hash());
        valid_vk_hash.unset_free_witness_tag();
        vk_hash = field_ct::conditional_assign(predicate, vk_hash, valid_vk_hash);
    }

    // Recursively verify the proof
    auto vkey = std::make_shared<RecursiveVerificationKey>(vk_fields);
    auto vk_and_hash = std::make_shared<RecursiveVKAndHash>(vkey, vk_hash);
    RecursiveVerifier verifier(vk_and_hash);
    UltraRecursiveVerifierOutput<Builder> verifier_output = verifier.verify_proof(proof_fields);

    return verifier_output;
}

#define INSTANTIATE_HONK_RECURSION_CONSTRAINT(Flavor, IO)                                                              \
    template HonkRecursionConstraintOutput<typename Flavor::CircuitBuilder>                                            \
    create_honk_recursion_constraints<Flavor, IO>(typename Flavor::CircuitBuilder & builder,                           \
                                                  const RecursionConstraint& input);

INSTANTIATE_HONK_RECURSION_CONSTRAINT(UltraRecursiveFlavor_<UltraCircuitBuilder>,
                                      stdlib::recursion::honk::DefaultIO<UltraCircuitBuilder>)
INSTANTIATE_HONK_RECURSION_CONSTRAINT(UltraRecursiveFlavor_<UltraCircuitBuilder>, stdlib::recursion::honk::RollupIO)
INSTANTIATE_HONK_RECURSION_CONSTRAINT(UltraRecursiveFlavor_<MegaCircuitBuilder>,
                                      stdlib::recursion::honk::DefaultIO<MegaCircuitBuilder>)
INSTANTIATE_HONK_RECURSION_CONSTRAINT(UltraZKRecursiveFlavor_<MegaCircuitBuilder>,
                                      stdlib::recursion::honk::DefaultIO<MegaCircuitBuilder>)
INSTANTIATE_HONK_RECURSION_CONSTRAINT(UltraZKRecursiveFlavor_<UltraCircuitBuilder>,
                                      stdlib::recursion::honk::DefaultIO<UltraCircuitBuilder>)

#undef INSTANTIATE_HONK_RECURSION_CONSTRAINT

} // namespace acir_format

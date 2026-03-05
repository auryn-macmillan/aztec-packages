#pragma once
#include <cstdint>
#include <vector>

namespace acir_format {

/**
 * @brief Represents a phase barrier in a multi-phase circuit.
 *
 * @details A phase barrier marks a boundary between circuit phases. When the prover
 * reaches a phase barrier, it must:
 * 1. Commit to the witness values specified by commit_witnesses using KZG
 * 2. Derive Fiat-Shamir challenge(s) from the commitment via the transcript
 * 3. Inject the challenge(s) into challenge_outputs witness indices
 *
 * The verifier independently reconstructs the same challenges from the proof's
 * commitments, ensuring soundness.
 *
 * Phase barriers do not directly generate circuit gates. Instead, they inform the
 * Oink prover/verifier to insert additional commitment rounds into the transcript
 * before the standard wire commitment rounds.
 */
struct PhaseBarrierConstraint {
    /// Sequential phase identifier (0, 1, 2, ...). Determines the order of
    /// commitment rounds in the transcript.
    uint32_t phase_id;

    /// Witness indices whose values the backend should commit to before
    /// deriving the challenge.
    std::vector<uint32_t> commit_witnesses;

    /// Witness indices that receive the backend-derived challenge value(s).
    std::vector<uint32_t> challenge_outputs;

    friend bool operator==(PhaseBarrierConstraint const& lhs, PhaseBarrierConstraint const& rhs) = default;
};

} // namespace acir_format

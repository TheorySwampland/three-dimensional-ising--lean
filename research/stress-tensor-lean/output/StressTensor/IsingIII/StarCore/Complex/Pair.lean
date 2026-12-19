module

public import StressTensor.IsingIII.StarCore.Field.Main

/-! Weak commutant pairing for a single smeared joint field. The
relation used for the converse consists of all pairs satisfying the
tests against the adjoint action on the common domain. -/

@[expose] public section
namespace StressTensor.IsingIII.StarCore

open QFTInfra.WightmanAxiom
open UniqueCFT.Entropy.PulseWord.Algebra
open StressTensor.IsingIII.RealTime.Schur
open scoped InnerProductSpace

variable {E Label : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {J : JointField 2 E Label} {M : VonNeumannAlgebra E}
    {a : JointField.Letter 2 Label}

/-- The commutant pairing characterizes a local slot, even when the
commutant does not preserve the common domain. -/
theorem localSlot_iff_pair :
    LocalSlot J M a ↔ ∀ (ξ η : J.domain) (B : E →L[ℂ] E), B ∈ M.commutant →
      ⟪B (J.act a.1 a.2 ξ).val, η.val⟫_ℂ =
        ⟪B ξ.val, (J.act (J.adjoint a.1) (JointField.conjugate a.2) η).val⟫_ℂ := by
  constructor
  · rintro ⟨G, hG, h, hs⟩ ξ η B hB
    exact hs η _ (hG B hB _ (h ξ))
  intro h
  let A := J.act (J.adjoint a.1) (JointField.conjugate a.2)
  let G : Submodule ℂ (Double.Space E) := {
    carrier := {z | ∀ (η : J.domain) (B : E →L[ℂ] E), B ∈ M.commutant →
      ⟪B z.snd, η.val⟫_ℂ = ⟪B z.fst, (A η).val⟫_ℂ}
    zero_mem' := by
      intro η B _
      change ⟪B 0, η.val⟫_ℂ = ⟪B 0, (A η).val⟫_ℂ
      rw [map_zero, inner_zero_left, inner_zero_left]
    add_mem' := by
      intro v w hv hw η B hB
      change ⟪B (v.snd + w.snd), η.val⟫_ℂ = ⟪B (v.fst + w.fst), (A η).val⟫_ℂ
      rw [map_add, map_add, inner_add_left, inner_add_left, hv η B hB, hw η B hB]
    smul_mem' := by
      intro c v hv η B hB
      change ⟪B (c • v.snd), η.val⟫_ℂ = ⟪B (c • v.fst), (A η).val⟫_ℂ
      rw [map_smul, map_smul, inner_smul_left, inner_smul_left, hv η B hB] }
  refine ⟨G, ?_, fun ξ => h ξ, ?_⟩
  · intro T hT z hz η B hB
    exact hz η (B * T) (mul_mem hB hT)
  · intro η z hz
    exact hz η 1 (one_mem _)

end StressTensor.IsingIII.StarCore

module

public import UniqueCFT.Conformal.Pressure.Detector

/-!
# The joint vector is a bounded commutant perturbation of the reference

Each nonzero weight can be inverted on the finite detector. A single
matrix row on the purification index then sends every weighted reference
coordinate to its exact exchanged joint coordinate.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open PulseWord.Algebra PulseWord.Algebra.Amplification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F M : VonNeumannAlgebra H} {Ω : H} {n : ℕ} [NeZero n] (e : Chart F n)

theorem joint_apply (Ω : H) (i : Fin n) :
    joint e Ω i = put (0 : Fin n) (e.unit 0 i Ω) := by
  change entry (exchange (chart e)) i 0 (put (0 : Fin n) Ω) = _
  rw [exchange, entry_blocks]
  change diag (Fin n) (e.unit 0 i) (put (0 : Fin n) Ω) = _
  rw [diag_put]

theorem joint_representative (hc : Cyclic M Ω) (hp : Apart M F) :
    ∃ Z ∈ (algebra n M).commutant, Z (reference e Ω) = joint e Ω := by
  let c (i : Fin n) := (Real.sqrt (e.spectrum.weights Ω i) : ℂ)
  have hn (i : Fin n) : c i ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (weight_pos e hc hp i)).ne'
  let T (j i : Fin n) := if j = 0 then (c i)⁻¹ • e.unit 0 i else 0
  have hm : blocks T ∈ ampli (Fin n) F := by
    apply blocks_mem
    intro j i
    unfold T
    split
    · exact F.toStarSubalgebra.smul_mem (e.unit_mem _ _) _
    · exact zero_mem _
  have h := ampli_apart (Fin n) (ampli_apart (Fin n) hp.symm).symm
  refine ⟨diag (Fin n) (blocks T), h.symm (diag_mem _ hm), ?_⟩
  apply PiLp.ext
  intro i
  rw [diag_apply, reference_apply, map_smul, joint_apply]
  apply PiLp.ext
  intro j
  change c i • entry (blocks T) j i Ω = _
  rw [entry_blocks, put_apply]
  by_cases he : j = 0
  · subst j
    rw [show T 0 i = (c i)⁻¹ • e.unit 0 i by simp [T], smul_apply, smul_inv_smul₀ (hn i),
      ite_eq_left rfl]
  · simp [T, he]

end UniqueCFT.Entropy.Pressure
end

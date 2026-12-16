module

public import UniqueCFT.Field.Spectrum.Source
public import UniqueCFT.Field.Spectrum.Multiplier

/-! A time translation of the right factor of a Wightman tensor in
the flattened coordinates of OS II. The signs reflect the translation
of tests and the positive exponential in the physics Fourier transform. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open OSReconstruction Filter MeasureTheory
open QFTInfra.Foundation
open scoped SchwartzMap FourierTransform Real

variable {d n m : ℕ} [NeZero d]

private theorem tensor_right (φ : 𝓢(Fin n → ℝ, ℂ)) (ψ : 𝓢(Fin m → ℝ, ℂ))
    (a : Fin m → ℝ) (t : ℝ) :
    φ.tensorProduct (SCV.translateSchwartz (t • a) ψ) =
      SCV.translateSchwartz (t • zeroHeadBlockShift (m := n) a) (φ.tensorProduct ψ) := by
  apply SchwartzMap.ext
  intro x
  have h₁ (y : Fin (n+m) → ℝ) : splitFirst n m (t • y) = t • splitFirst n m y := rfl
  have h₂ (y : Fin (n+m) → ℝ) : splitLast n m (t • y) = t • splitLast n m y := rfl
  rw [SCV.translateSchwartz_apply, SchwartzMap.tensorProduct_apply, SchwartzMap.tensorProduct_apply,
    SCV.translateSchwartz_apply, splitFirst_add, splitLast_add, h₁, h₂,
    splitFirst_zeroHeadBlockShift_eq_zero, splitLast_zeroHeadBlockShift_eq, smul_zero, add_zero]

private theorem reindex_translation {n m : ℕ} (h : n = m)
    (φ : 𝓢(Fin n → ℝ, ℂ)) (a : Fin n → ℝ) (t : ℝ) :
    reindexSchwartzFin h (SCV.translateSchwartz (t • a) φ) =
      SCV.translateSchwartz (t • castFinCLE h a) (reindexSchwartzFin h φ) := by
  apply SchwartzMap.ext
  intro x
  rw [reindexSchwartzFin_apply, SCV.translateSchwartz_apply, SCV.translateSchwartz_apply,
    reindexSchwartzFin_apply, map_add (castFinCLE h).symm, map_smul (castFinCLE h).symm,
    ContinuousLinearEquiv.symm_apply_apply]

omit [NeZero d] in
theorem flatten_timeShift (ψ : Test d n) (t : ℝ) :
    OSReconstruction.flattenSchwartzNPoint (d := d) (timeShiftSchwartzNPoint (d := d) t ψ) =
      SCV.translateSchwartz (t • flatTimeShiftDirection d n)
        (OSReconstruction.flattenSchwartzNPoint (d := d) ψ) := by
  apply SchwartzMap.ext
  intro x
  rw [OSReconstruction.flattenSchwartzNPoint_apply, SCV.translateSchwartz_apply,
    OSReconstruction.flattenSchwartzNPoint_apply,
    timeShiftSchwartzNPoint_apply]
  apply congrArg ψ
  exact (unflatten_add_flatTimeShiftDirection (d := d) (n := n) x t).symm

theorem flatten_tensor_shift (φ : Test d n) (ψ : Test d (m+1)) (t : ℝ) :
    OSReconstruction.flattenSchwartzNPoint (d := d) (φ.conjTensorProduct
      (timeShiftSchwartzNPoint (d := d) t ψ)) =
    SCV.translateSchwartz (t • section43SuccRightTimeShiftFlatDirection d n m)
      (OSReconstruction.flattenSchwartzNPoint (d := d) (φ.conjTensorProduct ψ)) := by
  rw [flatten_conjTensorProduct_eq_reindex_tensor,
    flatten_conjTensorProduct_eq_reindex_tensor, flatten_timeShift, tensor_right,
    reindex_translation, section43SuccRightTimeShiftFlatDirection_eq_flatTimeShiftDirection]

theorem phase_shift (t : ℝ) (ξ : Fin ((n + (m+1)) * (d+1)) → ℝ) :
    Complex.exp (-(Complex.I * ∑ i, ((t • section43SuccRightTimeShiftFlatDirection d n m) i : ℂ)
      * (ξ i : ℂ))) = phase t (section43SuccRightEtaCLM d n m ξ) := by
  rw [phase, frequency, section43SuccRightEtaCLM_apply]
  apply congrArg Complex.exp
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]
  push_cast
  field_simp

end UniqueCFT.GNS.Spectrum.Wick
end

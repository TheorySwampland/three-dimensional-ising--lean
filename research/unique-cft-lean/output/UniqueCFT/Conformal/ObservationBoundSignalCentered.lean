module

public import UniqueCFT.Conformal.ObservationBoundSignalComparison
public import UniqueCFT.Conformal.ObservationBoundDensityRestricted
public import UniqueCFT.Observation.MaskMirrorSample
import UniqueCFT.Observation.MaskKernel
import Mathlib.MeasureTheory.Function.Jacobian

/-! The inverse Jacobian on a compact translated chart. The image can
intersect arbitrary sampling fibers. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Tiling

open MeasureTheory QFTInfra.Foundation Filter

variable {z b x : Space} {W : Set Space}

theorem hasFDerivAt_centeredMap (hx : 0 < centeredDenom z b x) :
    HasFDerivAt (centeredMap z b) (specialDifferential b (x - z)) x := by
  have hi : HasFDerivAt (fun u : Space => u - z) (ContinuousLinearMap.id ℝ Space) x :=
    (hasFDerivAt_id x).sub_const z
  exact ((hasFDerivAt_specialMap (b := b) (z := x - z) hx).comp x hi).const_add z

theorem compact_centered_image (hW : IsCompact W) (hr : ∀ x ∈ W, 0 < centeredDenom z b x) :
    IsCompact (centeredMap z b '' W) :=
  hW.image_of_continuousOn fun x hx => (hasFDerivAt_centeredMap (hr x hx)).continuousAt.continuousWithinAt

theorem integral_centered_inverse (hW : IsCompact W) (hr : ∀ x ∈ W, 0 < centeredDenom z b x)
    (g : Space → ℝ) :
    (∫ x in W, g x) = ∫ y in centeredMap z b '' W,
      centeredDenom z b (centeredMap z (-b) y) ^ 3 * g (centeredMap z (-b) y) := by
  let Y := centeredMap z b '' W
  have hr' (y : Space) (hy : y ∈ Y) : 0 < centeredDenom z (-b) y := by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [centeredDenom_neg_centeredMap (hr x hx)]
    exact inv_pos.mpr (hr x hx)
  have he : centeredMap z (-b) '' Y = W := by
    ext x
    constructor
    · rintro ⟨y, ⟨u, hu, rfl⟩, rfl⟩
      rwa [centeredMap_neg_centeredMap (hr u hu)]
    · intro hx
      exact ⟨_, ⟨x, hx, rfl⟩, centeredMap_neg_centeredMap (hr x hx)⟩
  have hm : MeasurableSet Y := (compact_centered_image hW hr).measurableSet
  calc
    _ = ∫ x in centeredMap z (-b) '' Y, g x := by rw [he]
    _ = _ := by
      rw [integral_image_eq_integral_abs_det_fderiv_smul volume hm
        (f' := fun y => specialDifferential (-b) (y - z))
        (fun y hy => (hasFDerivAt_centeredMap (hr' y hy)).hasFDerivWithinAt)
        (fun x hx y hy h => centeredMap_injective (hr' x hx) (hr' y hy) h)]
      refine setIntegral_congr_fun hm fun y hy => ?_
      have hd := centeredDenom_neg_centeredMap (hr' y hy)
      rw [neg_neg] at hd
      rw [smul_eq_mul, hd, abs_det_specialDifferential (hr' y hy)]
      rfl

/-- Bound the squared integral of a profile chosen by its image in one
sampling fiber. The profile itself need only be bounded after weighting
by the square root of the inverse Jacobian. -/
theorem integral_centered_fiber_le (hW : IsCompact W)
    (hr : ∀ x ∈ W, 0 < centeredDenom z b x)
    (A : Space → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ x ∈ W, A x ^ 2 * centeredDenom z b x ^ 3 ≤ K)
    (U : Set Space) (hm : MeasurableSet U) (hf : volume U ≠ ⊤) :
    (∫ x in W, (A x * U.indicator (fun _ => (1 : ℝ)) (centeredMap z b x)) ^ 2) ≤
      volume.real U * K := by
  let Y := centeredMap z b '' W
  have hY : IsFiniteMeasure (volume.restrict Y) :=
    isFiniteMeasure_restrict.mpr (compact_centered_image hW hr).measure_lt_top.ne
  have hi : Integrable (U.indicator (fun _ => K)) (volume.restrict Y) :=
    (integrable_const K).indicator hm
  rw [integral_centered_inverse hW hr]
  refine (integral_mono_of_nonneg ?_ hi ?_).trans ?_
  · filter_upwards [ae_restrict_mem (compact_centered_image hW hr).measurableSet] with y hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [centeredMap_neg_centeredMap (hr x hx)]
    exact mul_nonneg (pow_nonneg (hr x hx).le _) (sq_nonneg _)
  · filter_upwards [ae_restrict_mem (compact_centered_image hW hr).measurableSet] with y hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [centeredMap_neg_centeredMap (hr x hx)]
    by_cases h : centeredMap z b x ∈ U
    · simp only [Set.indicator_of_mem h, mul_one]
      rw [mul_comm]
      exact hA x hx
    · simp [h]
  · rw [setIntegral_indicator hm, setIntegral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (measureReal_mono Set.inter_subset_right hf) hK

end UniqueCFT.Observation.Tiling
end

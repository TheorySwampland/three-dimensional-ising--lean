module

public import StressTensor.Affine.Translation.Bound

/-! Truncation of an observation test. Only its fourth moment and the
second moment of the score are needed, both under the physical law. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open MeasureTheory UniqueCFT.Observation

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {u f g : X → ℝ} {B C d R : ℝ}

def cutAt (R x : ℝ) := if |x| ≤ R then x / R else 0

theorem measurable_cutAt (R : ℝ) : Measurable (cutAt R) :=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    (measurable_id.div_const R) measurable_const

theorem cutAt_le (hR : 0 < R) (x : ℝ) : |cutAt R x| ≤ 1 := by
  rw [cutAt]
  split
  · rwa [abs_div, abs_of_pos hR, div_le_iff₀ hR, one_mul]
  simp

theorem cutAt_sq (hR : 0 < R) (x : ℝ) :
    (x - R * cutAt R x)^2 ≤ R⁻¹^2 * |x|^4 := by
  rw [cutAt]
  split
  · rw [mul_div_cancel₀ _ hR.ne', sub_self, zero_pow (by decide : 2 ≠ 0)]
    positivity
  rename_i h
  have h' := pow_le_pow_left₀ hR.le (le_of_not_ge h) 2
  rw [mul_zero, sub_zero, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left h' (sq_nonneg _)).trans_eq
    (by rw [← sq_abs x]; ring)

omit [IsProbabilityMeasure μ] in
theorem pair_approx (hu : L2Bound μ u C) (hg : MemLp g 2 μ) (he : L2Bound μ (f-g) B)
    (h : |∫ x, u x * g x ∂μ| ≤ d) :
    |∫ x, u x * f x ∂μ| ≤ d + C*B := by
  have h' := Local.pair_l2 hu he
  have heq : (fun x => u x * f x) = fun x => u x * g x + u x * (f-g) x := by
    ext
    rw [Pi.sub_apply]
    ring
  have hi : Integrable (fun x => u x * g x) μ := hu.memLp.integrable_mul hg
  have hj : Integrable (fun x => u x * (f-g) x) μ := hu.memLp.integrable_mul he.memLp
  rw [heq, integral_add hi hj]
  exact (abs_add_le _ _).trans (add_le_add h h')

theorem pair_truncated (hu : L2Bound μ u C) (hm : Measurable f) (hB : 0 ≤ B)
    (hf : IntegralBound μ (fun x => |f x|^4) (B^2)) (hR : 0 < R)
    (h : |∫ x, u x * cutAt R (f x) ∂μ| ≤ d) :
    |∫ x, u x * f x ∂μ| ≤ R*d + C*(R⁻¹*B) := by
  let g := fun x => R * cutAt R (f x)
  have hm' : Measurable (fun x => cutAt R (f x)) := (measurable_cutAt _).comp hm
  have hg : MemLp g 2 μ := by
    have hi : MemLp (fun x => cutAt R (f x)) 2 μ :=
      MemLp.of_bound hm'.aestronglyMeasurable 1
        (.of_forall fun x => (Real.norm_eq_abs _).trans_le (cutAt_le hR _))
    exact hi.const_mul _
  refine pair_approx hu hg ?_ ?_
  · have hE : IntegralBound μ (fun x => (f x - g x)^2) (R⁻¹^2 * B^2) :=
      (hf.scale (sq_nonneg R⁻¹)).mono
        ((hm.sub (measurable_const.mul hm')).pow_const _) (fun _ => sq_nonneg _)
        (fun x => cutAt_sq hR (f x))
    exact L2Bound.of_integral_le
      ((memLp_two_iff_integrable_sq (hm.aestronglyMeasurable.sub hg.aestronglyMeasurable)).mpr
        hE.integrable) (by positivity) (hE.le.trans_eq (mul_pow _ _ _).symm)
  simp only [g, mul_left_comm (u _) R, integral_const_mul, abs_mul, abs_of_pos hR]
  exact mul_le_mul_of_nonneg_left h hR.le

end StressTensor.Affine.Translation
end


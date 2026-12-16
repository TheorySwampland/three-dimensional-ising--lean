module

public import UniqueCFT.Geometry.Cone.TwoEnds
import UniqueCFT.Analysis.Abel.HalfLine

/-! Absolute integrability of a rectangular difference. The bound on the
residual is required only on intervals containing the given central one,
which is exactly the support of the two differences of kernels. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Cone

open MeasureTheory UniqueCFT.Abel

variable {a p : ℝ} {q : ℝ → ℝ} {L : ℝ → ℝ → ℝ}
  {x y x₀ x₁ y₀ y₁ : ℝ}

/-- The centered interval reading divided by length is uniformly bounded
as both endpoints move outwards, with no global growth assumption. -/
theorem TwoEnds.residual_bound (h : TwoEnds a p q L) (hxy : a < y - x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r z : ℝ, r ≤ x → y ≤ z → |residual p L r z| ≤ M := by
  have hd := h.base.trans_lt hxy
  let U := |p| + |L x (y - x)| / (y - x)
  let V := 1 + (|x| + |y|) / (y - x)
  have hU : 0 ≤ U := by unfold U; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  refine ⟨U + |2 * p| * V * V, by positivity, ?_⟩
  intro r z hr hz
  have hl : y - x ≤ z - r := sub_le_sub hz hr
  have hp := hd.trans_le hl
  have h₁ : |L r (z - r) / (z - r)| ≤ U := by
    have hub := (div_le_iff₀ hp).mpr (h.upper r _ (hxy.trans_le hl))
    have hlo := div_le_div_of_nonneg_right
      (neg_abs_le (L x (y - x)) |>.trans (h.inclusion x y r z hxy hr hz)) hp.le
    rw [neg_div] at hlo
    unfold U
    exact abs_le.mpr ⟨by linarith [abs_nonneg p,
        div_le_div_of_nonneg_left (abs_nonneg (L x (y - x))) hd hl],
      by linarith [le_abs_self p, div_nonneg (abs_nonneg (L x (y - x))) hd.le]⟩
  have h₂ (w : ℝ) (hw : |w| ≤ z - r + (|x| + |y|)) : |w / (z - r)| ≤ V := by
    rw [abs_div, abs_of_pos hp]
    refine (div_le_div_of_nonneg_right hw hp.le).trans ?_
    rw [add_div, div_self hp.ne']
    exact add_le_add_right (div_le_div_of_nonneg_left (by positivity) hd hl) _
  have hr' := h₂ r (abs_le.mpr ⟨by linarith [neg_le_abs y, abs_nonneg x],
    by linarith [le_abs_self x, abs_nonneg y]⟩)
  have hz' := h₂ z (abs_le.mpr ⟨by linarith [neg_le_abs y, abs_nonneg x],
    by linarith [le_abs_self x, abs_nonneg y]⟩)
  rw [show residual p L r z = L r (z - r) / (z - r) +
    2 * p * (r / (z - r)) * (z / (z - r)) by unfold residual; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul (2 * p)]
  exact add_le_add h₁ (mul_le_mul (mul_le_mul_of_nonneg_left hr' (abs_nonneg _)) hz'
    (abs_nonneg _) (by positivity))

/-- Independent kernel differences on the two sides justify the change
of order. Neither individual unsummed kernel is required to be integrable. -/
theorem TwoEnds.difference_integrable (h : TwoEnds a p q L)
    (hx : x₀ < x₁) (hy : y₀ < y₁) (hxy : a < y₀ - x₁) :
    Integrable (fun w : ℝ × ℝ =>
      (kernel (x₁ - w.1) - kernel (x₀ - w.1)) *
      (kernel (w.2 - y₁) - kernel (w.2 - y₀)) * residual p L w.1 w.2)
        (volume.prod volume) := by
  obtain ⟨M, hM, hb⟩ := h.residual_bound hxy
  have hi := (kernel_diff_integrable x₀ x₁).mul_prod (kernel_diff_integrable_right y₀ y₁)
  apply Integrable.mono' (hi.norm.mul_const M)
  · exact ((Measurable.mul (by fun_prop) (by fun_prop)).mul
      h.measurable_residual).aestronglyMeasurable
  filter_upwards with w
  rw [norm_mul, Real.norm_eq_abs (residual _ _ _ _)]
  by_cases hl : w.1 ≤ x₁
  · by_cases hr : y₀ ≤ w.2
    · exact mul_le_mul_of_nonneg_left (hb _ _ hl hr) (norm_nonneg _)
    · have ht := (not_le.mp hr).le
      simp only [kernel_zero (sub_nonpos.mpr ht), kernel_zero (sub_nonpos.mpr (ht.trans hy.le)),
        sub_self, mul_zero, norm_zero, zero_mul, le_refl]
  · have ht := (not_le.mp hl).le
    simp only [kernel_zero (sub_nonpos.mpr ht), kernel_zero (sub_nonpos.mpr (hx.le.trans ht)),
      sub_self, zero_mul, norm_zero, le_refl]

end UniqueCFT.Geometry.Cone
end

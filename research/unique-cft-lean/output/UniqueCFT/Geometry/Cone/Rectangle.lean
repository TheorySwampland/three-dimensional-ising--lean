module

public import UniqueCFT.Geometry.Cone.Bound
public import UniqueCFT.Geometry.Cone.Pair
public import UniqueCFT.Analysis.Secant

/-! Commuting the two Abel averages after a rectangular difference gives
a four-point identity for the secants. Their rigidity implies a quadratic
cap deficit before either one-sided average is inverted. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Cone

open MeasureTheory UniqueCFT.Abel
open scoped Real

variable {a p : ℝ} {q : ℝ → ℝ} {L : ℝ → ℝ → ℝ}

/-- The two evaluation orders compute the same absolutely convergent
integral. Their difference is a mixed difference of the secant slope. -/
theorem TwoEnds.separated (h : TwoEnds a p q L) :
    SeparatedSecant (fun T => q T - p * T^2) a := by
  intro x₀ x₁ y₀ y₁ hx hsep hy
  let f (T : ℝ) := q T - p * T ^ 2
  let H := residual p L
  let K (x r : ℝ) := kernel (x - r)
  let J (y z : ℝ) := kernel (z - y)
  have hxy : a < y₀ - x₁ := by linarith
  have hs : x₁ < y₀ := sub_pos.mp (h.base.trans_lt hxy)
  have h₀ (y : ℝ) (hy' : y₀ ≤ y) (r : ℝ) (hr : K x₁ r - K x₀ r ≠ 0) :
      RayIntegral (fun z => H r z * J y z) (rayValue f y (y - r)) := by
    have hr' : r < x₁ := by
      by_contra! he
      exact hr (by unfold K; rw [ kernel_zero (sub_nonpos.mpr he),
        kernel_zero (sub_nonpos.mpr (hx.le.trans he)), sub_zero])
    exact h.right_ray (hxy.trans_le (sub_le_sub hy' hr'.le))
  have h₁ (x : ℝ) (hx' : x ≤ x₁) (z : ℝ) (hz : J y₁ z - J y₀ z ≠ 0) :
      RayIntegral (fun r => H r z * K x r) (rayValue f x (z - x)) := by
    have hz' : y₀ < z := by
      by_contra! he
      exact hz (by unfold J; rw [ kernel_zero (sub_nonpos.mpr (he.trans hy.le)),
        kernel_zero (sub_nonpos.mpr he), sub_zero])
    exact h.left_ray (hxy.trans_le (sub_le_sub hz'.le hx'))
  have hv := pair_difference H (K x₀) (K x₁) (J y₀) (J y₁)
    (fun r => rayValue f y₀ (y₀ - r)) (fun r => rayValue f y₁ (y₁ - r))
    (h₀ _ le_rfl) (h₀ _ hy.le)
    (right_pair f (hx.trans hs)) (right_pair f ((hx.trans hs).trans hy))
    (right_pair f hs) (right_pair f (hs.trans hy))
  have hw := pair_difference (fun z r => H r z) (J y₀) (J y₁) (K x₀) (K x₁)
    (fun z => rayValue f x₀ (z - x₀)) (fun z => rayValue f x₁ (z - x₁))
    (h₁ _ hx.le) (h₁ _ le_rfl)
    (left_pair f (hx.trans hs)) (left_pair f hs)
    (left_pair f ((hx.trans hs).trans hy)) (left_pair f (hs.trans hy))
  have he : (∫ r, ∫ z, (K x₁ r - K x₀ r) * (J y₁ z - J y₀ z) * H r z) =
      ∫ z, ∫ r, (J y₁ z - J y₀ z) * (K x₁ r - K x₀ r) * H r z := by
    rw [integral_integral_swap (f := fun r z => (K x₁ r - K x₀ r) *
      (J y₁ z - J y₀ z) * H r z) (h.difference_integrable hx hy hxy)]
    simp_rw [mul_comm (K x₁ _ - K x₀ _)]
  rw [hv, hw] at he
  apply mul_left_cancel₀ (show -2 * π ≠ 0 by exact mul_ne_zero (by norm_num) Real.pi_pos.ne')
  change -2 * π * ((f y₁ - f x₁) / (y₁ - x₁) - (f y₁ - f x₀) / (y₁ - x₀)) =
    -2 * π * ((f y₀ - f x₁) / (y₀ - x₁) - (f y₀ - f x₀) / (y₀ - x₀))
  simp only [sub_div]
  linear_combination he

/-- The quadratic coefficient remains unspecified until one cap
average is inverted at the infinite endpoint. -/
theorem TwoEnds.quadratic (h : TwoEnds a p q L) :
    ∃ A B C : ℝ, ∀ T, q T = A * T ^ 2 + B * T + C := by
  obtain ⟨A, B, C, he⟩ := quadratic_of_secant h.base h.separated
  refine ⟨A + p, B, C, fun T => ?_⟩
  linear_combination he T

end UniqueCFT.Geometry.Cone
end

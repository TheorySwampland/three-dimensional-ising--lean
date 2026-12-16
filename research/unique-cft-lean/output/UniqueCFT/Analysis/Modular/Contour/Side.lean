module

public import UniqueCFT.Analysis.Modular.Contour.Pole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform decay on both vertical sides of the expanding rectangle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Contour

open Complex Filter Set
open scoped Real Topology

variable {w : ℂ} {f : ℂ → ℂ} {M : ℝ}

theorem quotient_bound (hw : 1 ≤ |w.re|) :
    ‖exp (w / 2) / (exp w - 1)‖ ≤ 2 * Real.exp (-|w.re| / 2) := by
  rw [norm_div, Complex.norm_exp, div_ofNat_re]
  rcases le_total 0 w.re with h | h
  · rw [abs_of_nonneg h] at hw ⊢
    have hl : Real.exp w.re / 2 ≤ ‖exp w - 1‖ := by
      have := norm_sub_norm_le (exp w) 1
      rw [Complex.norm_exp, norm_one] at this
      linarith [Real.add_one_le_exp w.re]
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hl)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl (by positivity))
    rw [show 2 * Real.exp (-w.re / 2) * (Real.exp w.re / 2) =
      Real.exp (-w.re / 2) * Real.exp w.re by ring, ← Real.exp_add]
    congr 1
    ring
  · rw [abs_of_nonpos h] at hw ⊢
    have hu : Real.exp w.re ≤ 1 / 2 := by
      have he := Real.add_one_le_exp (-w.re)
      rw [Real.exp_neg, le_inv_comm₀ (by linarith) (Real.exp_pos _)] at he
      rw [← one_div] at he
      exact he.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
    have hl : 1 / 2 ≤ ‖exp w - 1‖ := by
      have := norm_sub_norm_le 1 (exp w)
      rw [Complex.norm_exp, norm_one, norm_sub_rev] at this
      linarith
    rw [neg_neg, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hl)]
    exact le_trans (by apply le_of_eq; ring) (mul_le_mul_of_nonneg_left hl (by positivity))

theorem regular_bound (hb : ∀ z : ℂ, |z.im| ≤ π → ‖f z‖ ≤ M)
    (hy : |w.im| ≤ π) (hx : 1 ≤ |w.re|) :
    ‖regular f w‖ ≤ (M + M) * (2 * Real.exp (-|w.re| / 2)) := by
  have hn : w ≠ 0 := by rintro rfl; norm_num at hx
  rw [regular_eq f hn, norm_mul]
  exact mul_le_mul ((norm_sub_le _ _).trans
    (add_le_add (hb w hy) (hb 0 (by simp [Real.pi_pos.le]))))
    (quotient_bound hx) (norm_nonneg _) (by
      have := (norm_nonneg _).trans (hb w hy)
      positivity)

/-- The boundary integral on a vertical side tends to zero as that side
moves to either end of the strip. -/
theorem side_tendsto_zero (hb : ∀ z : ℂ, |z.im| ≤ π → ‖f z‖ ≤ M)
    {u : ℝ → ℝ} (hu : Tendsto (fun t => |u t|) atTop atTop) :
    Tendsto (fun t => ∫ y : ℝ in -π..π, regular f (u t + y * I)) atTop (𝓝 0) := by
  have he := Real.tendsto_exp_atBot.comp
    ((tendsto_neg_atTop_atBot.comp hu).atBot_div_const (by norm_num : (0 : ℝ) < 2))
  have h := ((he.const_mul 2).const_mul (M + M)).mul_const |π - -π|
  simp only [Function.comp_def, mul_zero, zero_mul] at h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [hu.eventually_ge_atTop 1] with t ht
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  rw [uIoc_of_le (by linarith [Real.pi_pos] : -π ≤ π)] at hy
  have hy' : |y| ≤ π := abs_le.mpr ⟨hy.1.le, hy.2⟩
  simpa using regular_bound (w := u t + y * I) hb (by simpa using hy') (by simpa using ht)

end UniqueCFT.Modular.Contour
end

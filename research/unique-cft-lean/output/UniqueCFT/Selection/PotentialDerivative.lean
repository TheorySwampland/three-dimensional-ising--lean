module

public import UniqueCFT.Selection.PotentialIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.Tactic.Linarith

/-! A one-sided bound suffices for integrability of the derivative
on each compact subinterval of the tail. This also removes a separate
regularity hypothesis in the averaged upper estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Set Filter
open scoped Interval

variable {M Y : ℝ → ℝ} {T : ℕ} {a b e A B C D : ℝ}

/-- Subtract the linear drift from a monotone function. -/
theorem SlopeControl.integrable_deriv (h : SlopeControl M T e)
    (ha : (T : ℝ) ≤ a) (hab : a ≤ b) : IntervalIntegrable (deriv M) volume a b := by
  let F := M + fun t : ℝ => t * e
  have hmono : MonotoneOn F [[a, b]] := by
    rw [uIcc_of_le hab]
    intro x hx y _ hxy
    change M x + x * e ≤ M y + y * e
    linarith only [h.loss (ha.trans hx.1) hxy]
  refine IntervalIntegrable.congr ?_
    (hmono.intervalIntegrable_deriv.sub (intervalIntegrable_const (c := e)))
  rw [uIoc_of_le hab]
  intro x hx
  have hx' := (h.diff x (ha.trans hx.1.le)).hasDerivAt.add ((hasDerivAt_id' x).mul_const e)
  change deriv F x - e = deriv M x
  rw [show deriv F x = deriv M x + 1 * e from hx'.deriv, one_mul, add_sub_cancel_right]

/-- The averaged cap follows from the one-sided derivative bound and
the upper comparison without any extra assumptions on the derivative. -/
theorem SlopeControl.cofinal_of_integral (h : SlopeControl M T e) (he : 0 ≤ e) (hC : 0 < C)
    (hp : PolynomialUpper (sample M))
    (hy : ∀ᶠ n : ℕ in atTop, IntervalIntegrable Y volume a n)
    (havg : ∀ᶠ n : ℕ in atTop, (∫ t in a..(n : ℝ), Y t) ≤ A + D * n)
    (hupper : ∀ᶠ t : ℝ in atTop, M t ≤ C * (B + Y t + deriv M t)) :
    CofinalBound (sample M) := by
  refine h.cofinal_of_average he hC hp hy ?_ havg hupper
  filter_upwards [eventually_ge_atTop T] with n hn
  exact h.integrable_deriv (Nat.cast_le.mpr hn) (lt_add_one _).le

end UniqueCFT.Selection
end

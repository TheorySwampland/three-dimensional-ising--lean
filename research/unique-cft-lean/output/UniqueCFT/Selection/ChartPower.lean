module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Signed powers turn a quadratic energy gain into a bound on distance
traveled. Splitting into positive and negative parts also covers a step
that crosses zero, with the same constant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

/-- The signed power of exponent 1-p, used to measure path length. -/
def signedPower (p x : ℝ) : ℝ := (max x 0) ^ (1 - p) - (max (-x) 0) ^ (1 - p)

@[simp] theorem signedPower_zero (p : ℝ) : signedPower p 0 = 0 := by
  simp only [signedPower, neg_zero, sub_self]

theorem continuous_signedPower {p : ℝ} (hp : p ≤ 1) : Continuous (signedPower p) :=
  ((continuous_id.max continuous_const).rpow_const
    (fun _ => Or.inr (sub_nonneg.mpr hp))).sub
  ((continuous_id.neg.max continuous_const).rpow_const (fun _ => Or.inr (sub_nonneg.mpr hp)))

theorem monotone_signedPower {p : ℝ} (hp : p ≤ 1) : Monotone (signedPower p) := by
  intro x y h
  exact sub_le_sub
    (Real.rpow_le_rpow (le_max_right _ _) (max_le_max_right _ h) (sub_nonneg.mpr hp))
    (Real.rpow_le_rpow (le_max_right _ _) (max_le_max_right _ (neg_le_neg h)) (sub_nonneg.mpr hp))

/-- The tangent to the concave power at the larger argument bounds the smaller. -/
private theorem positive_power_step {p x y B : ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hb : y ^ p ≤ B) :
    (1 - p) * (y - x) ≤ B * (y ^ (1 - p) - x ^ (1 - p)) := by
  rcases hxy.eq_or_lt with h | h
  · rw [h, sub_self, sub_self, mul_zero, mul_zero]
  have hy := hx.trans_lt h
  have hnonneg := sub_nonneg.mpr hp'.le
  have ht := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ x / y - 1 by linarith only [div_nonneg hx hy.le]) hnonneg (sub_le_self _ hp)
  rw [add_sub_cancel] at ht
  have hmul : y ^ p * y ^ (1 - p) = y := by
    rw [← Real.rpow_add hy, add_sub_cancel, Real.rpow_one]
  have he : y * ((x / y) ^ (1 - p)) = y ^ p * x ^ (1 - p) := by
    rw [Real.div_rpow hx hy.le, ← mul_div_assoc, div_eq_iff (Real.rpow_pos_of_pos hy _).ne',
      mul_right_comm (y ^ p), hmul]
  have hle := mul_le_mul_of_nonneg_left ht hy.le
  rw [he, mul_add, mul_one, mul_left_comm y (1 - p), mul_sub,
    mul_div_cancel₀ _ hy.ne', mul_one] at hle
  apply le_trans _ (mul_le_mul_of_nonneg_right hb
    (sub_nonneg.mpr (Real.rpow_le_rpow hx hxy hnonneg)))
  rw [mul_sub (y ^ p), hmul]
  linarith only [hle]

/-- A secant estimate that is uniform across all signs of the endpoints. -/
theorem signedPower_step {p x y B : ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    (hxy : x ≤ y) (hx : |x| ^ p ≤ B) (hy : |y| ^ p ≤ B) :
    (1 - p) * (y - x) ≤ B * (signedPower p y - signedPower p x) := by
  have hpos := positive_power_step hp hp' (le_max_right x 0) (max_le_max_right 0 hxy)
    ((Real.rpow_le_rpow (le_max_right _ _)
      (max_le (le_abs_self y) (abs_nonneg y)) hp).trans hy)
  have hneg := positive_power_step hp hp' (le_max_right (-y) 0)
    (max_le_max_right 0 (neg_le_neg hxy))
    ((Real.rpow_le_rpow (le_max_right _ _)
      (max_le (neg_le_abs x) (abs_nonneg x)) hp).trans hx)
  calc
    _ = (1 - p) * ((max y 0 - max (-y) 0) - (max x 0 - max (-x) 0)) := by
      rw [max_zero_sub_max_neg_zero_eq_self, max_zero_sub_max_neg_zero_eq_self]
    _ ≤ _ := by
      unfold signedPower
      linarith only [hpos, hneg]

/-- Constants in the energy, Łojasiewicz and path-increment inequalities. -/
structure PowerControl where
  p : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  nonneg : 0 ≤ p
  lt_one : p < 1
  gain : 0 < a
  slope : 0 ≤ b
  speed : 0 ≤ c

namespace PowerControl

variable (d : PowerControl)

/-- Energy gain and endpoint slope bounds for one step at scale v. -/
def Step (x y v : ℝ) : Prop :=
  0 ≤ v ∧ d.a * v ^ 2 ≤ y - x ∧ |x| ^ d.p ≤ d.b * v ∧ |y| ^ d.p ≤ d.b * v

/-- The primitive paying for motion in the observed metric. -/
def primitive (x : ℝ) : ℝ := (d.b * d.c / ((1 - d.p) * d.a)) * signedPower d.p x

theorem continuous_primitive : Continuous d.primitive :=
  continuous_const.mul (continuous_signedPower d.lt_one.le)

@[simp] theorem primitive_zero : d.primitive 0 = 0 := by
  simp [primitive]

theorem step_le {x y v : ℝ} (h : d.Step x y v) :
    d.c * v ≤ d.primitive y - d.primitive x := by
  obtain ⟨hv, hgain, hx, hy⟩ := h
  have hxy := sub_nonneg.mp ((mul_nonneg d.gain.le (sq_nonneg v)).trans hgain)
  have hp := sub_pos.mpr d.lt_one
  have hden := mul_pos hp d.gain
  have hm : ((1 - d.p) * d.a) * v ≤ d.b * (signedPower d.p y - signedPower d.p x) := by
    rcases hv.eq_or_lt with hzero | hpos
    · rw [← hzero, mul_zero]
      exact mul_nonneg d.slope (sub_nonneg.mpr (monotone_signedPower d.lt_one.le hxy))
    apply le_of_mul_le_mul_right _ hpos
    linarith only [(mul_le_mul_of_nonneg_left hgain hp.le).trans
      (signedPower_step d.nonneg d.lt_one hxy hx hy)]
  unfold primitive
  rw [← mul_sub, div_mul_eq_mul_div, le_div_iff₀ hden]
  linarith only [mul_le_mul_of_nonneg_left hm d.speed]

end PowerControl

open Filter
open scoped Topology BigOperators

variable {Z : Type*} [MetricSpace Z]

namespace PowerControl

variable (d : PowerControl)

/-- Small gain forces small terminal energy. This implication uses only
the step estimates, with no a priori limit of the energies. -/
theorem terminal_zero {u w : ℕ → ℝ}
    (h : ∀ᶠ j in atTop, ∃ v : ℝ, d.Step (u j) (w j) v)
    (hg : Tendsto (fun j => w j - u j) atTop (𝓝 0)) :
    Tendsto w atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hb : 0 < d.b + 1 := add_pos_of_nonneg_of_pos d.slope zero_lt_one
  have hε := div_pos (Real.rpow_pos_of_pos he d.p) hb
  filter_upwards [h, hg.eventually_lt_const (mul_pos d.gain (sq_pos_of_pos hε))] with j hj hj'
  obtain ⟨v, hv, hgain, _, hpow⟩ := hj
  rw [Real.dist_eq, sub_zero]
  by_contra! hlarge
  have hv' : ε ^ d.p / (d.b + 1) ≤ v := by
    rw [div_le_iff₀ hb]
    have hle := (Real.rpow_le_rpow he.le hlarge d.nonneg).trans hpow
    linarith only [hle, hv]
  exact hj'.not_ge ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hε.le hv' 2) d.gain.le).trans hgain)

/-- A path segment has energy gain and speed bounds on each step.
The nonnegative error allowance is the absolute value of r. -/
def Segment (z : ℕ → Z) (E v r : ℕ → ℝ) (l k : ℕ) : Prop :=
  ∀ n ∈ Finset.Ico l k, d.Step (E n) (E (n + 1)) (v n) ∧
    dist (z n) (z (n + 1)) ≤ d.c * v n + |r n|

/-- Telescoping the signed power gives the explicit length bound with losses. -/
theorem path_length {z : ℕ → Z} {E v r : ℕ → ℝ} {l k : ℕ} (hlk : l ≤ k)
    (h : d.Segment z E v r l k) :
    ∑ n ∈ Finset.Ico l k, dist (z n) (z (n + 1)) ≤
      d.primitive (E k) - d.primitive (E l) + ∑ n ∈ Finset.Ico l k, |r n| := by
  calc
    _ ≤ ∑ n ∈ Finset.Ico l k, (d.primitive (E (n + 1)) - d.primitive (E n) + |r n|) :=
      Finset.sum_le_sum fun n hn =>
        (h n hn).2.trans (add_le_add_left (d.step_le (h n hn).1) _)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_Ico_sub (fun n => d.primitive (E n)) hlk]

/-- If the endpoint energies and accumulated error vanish along a family of
segments, then the two limiting observations agree. -/
theorem same_endpoint {z : ℕ → ℕ → Z} {E v r : ℕ → ℕ → ℝ} {l k : ℕ → ℕ} {x y : Z}
    (h : ∀ᶠ j in atTop, l j ≤ k j ∧ d.Segment (z j) (E j) (v j) (r j) (l j) (k j))
    (hl : Tendsto (fun j => E j (l j)) atTop (𝓝 0))
    (hk : Tendsto (fun j => E j (k j)) atTop (𝓝 0))
    (hr : Tendsto (fun j => ∑ n ∈ Finset.Ico (l j) (k j), |r j n|) atTop (𝓝 0))
    (hx : Tendsto (fun j => z j (l j)) atTop (𝓝 x))
    (hy : Tendsto (fun j => z j (k j)) atTop (𝓝 y)) : x = y := by
  have hpc := d.continuous_primitive.tendsto 0
  have hbound := ((hpc.comp hk).sub (hpc.comp hl)).add hr
  have hle := le_of_tendsto_of_tendsto (hx.dist hy) hbound
    (h.mono fun j hj => (dist_le_Ico_sum_dist (z j) hj.1).trans (d.path_length hj.1 hj.2))
  rw [sub_self, add_zero] at hle
  exact dist_le_zero.mp hle

end PowerControl

end UniqueCFT.Selection
end

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Uniform powers from a quantitative gain at each doubling. The only
rounding loss comes from the last, possibly incomplete, dyadic interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Dyadic

open Filter
open scoped Topology

variable {L δ r R : ℝ}

/-- Choose a strictly positive exponent below any prescribed margin. -/
theorem small_exponent (hL : 1 < L) {m : ℝ} (hm : 0 < m) :
    ∃ δ : ℝ, 0 < δ ∧ δ < m ∧ (2 : ℝ) ^ δ ≤ L := by
  have ht : Tendsto (fun x : ℝ => (2 : ℝ) ^ x) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Real.rpow_zero] using
      ((Real.continuous_const_rpow (a := 2) (by norm_num)).continuousWithinAt
        (x := 0) (s := Set.Ioi 0)).tendsto
  obtain ⟨δ, hδ, h⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hm)).and
    (ht.eventually_le_const hL)).exists
  exact ⟨δ, hδ.1, hδ.2, h⟩

/-- Fit a dyadic radius between two real radii and bound the corresponding
power by a geometric product with one extra factor. -/
theorem bracket (hr : 0 < r) (hrR : r ≤ R) (hδ : 0 ≤ δ) (hL : (2 : ℝ)^δ ≤ L) :
    ∃ n : ℕ, 2^n * r ≤ R ∧ (R / r) ^ δ ≤ L * L ^ n := by
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ((one_le_div hr).mpr hrR)
    (by norm_num : (1 : ℝ) < 2)
  refine ⟨n, (le_div_iff₀ hr).mp hn, ?_⟩
  have h := Real.rpow_le_rpow (div_nonneg (hr.le.trans hrR) hr.le) hn'.le hδ
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm _ δ,
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)] at h
  rw [← pow_succ']
  exact h.trans (pow_le_pow_left₀ (by positivity) hL _)

/-- Geometric iteration of a lower bound on the gain at one doubling. -/
theorem iterate {B : ℝ → ℝ} {a : ℝ} (hL : 0 ≤ L)
    (hd : ∀ x, a ≤ x → L * B x ≤ B (2 * x)) (hr : 0 ≤ r) (ha : a ≤ r) (n : ℕ) :
    L ^ n * B r ≤ B (2 ^ n * r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hr' : r ≤ 2 ^ n * r :=
      le_mul_of_one_le_left hr (one_le_pow₀ (by norm_num))
    rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hL).trans (hd _ (ha.trans hr'))

/-- A monotone nonnegative quantity with a fixed gain at each doubling
has at least power growth between all intermediate radii. -/
theorem power_growth {B : ℝ → ℝ} (hb : Monotone B) (hn : ∀ x, 1 ≤ x → 0 ≤ B x)
    (hd : ∀ x, 1 ≤ x → L * B x ≤ B (2 * x))
    (hδ : 0 ≤ δ) (hL : (2 : ℝ) ^ δ ≤ L) (hr : 1 ≤ r) (hrR : r ≤ R) :
    (R / r) ^ δ * B r ≤ L * B R := by
  obtain ⟨n, hn', hu⟩ := bracket (zero_lt_one.trans_le hr) hrR hδ hL
  have hL0 : 0 ≤ L := (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) δ).trans hL
  calc
    _ ≤ L * L ^ n * B r := mul_le_mul_of_nonneg_right hu (hn _ hr)
    _ = L * (L ^ n * B r) := mul_assoc _ _ _
    _ ≤ L * B R := mul_le_mul_of_nonneg_left ((iterate hL0 hd
      (zero_le_one.trans hr) hr n).trans (hb hn')) hL0

/-- If B is comparable to x³ q(x)², any strict doubling gain for B
improves the lower power for q from 3/2 by a positive amount. -/
theorem lower_power_of_cube {B q : ℝ → ℝ} {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hq : ∀ x, 1 ≤ x → 0 ≤ q x) (hb : Monotone B)
    (hbound : ∀ x, 1 ≤ x → c * x ^ 3 * q x ^ 2 ≤ B x ∧ B x ≤ C * x ^ 3 * q x ^ 2)
    (hL : 1 < L) (hd : ∀ x, 1 ≤ x → L * B x ≤ B (2 * x)) :
    ∃ p A : ℝ, 1 < p ∧ p < 3/2 ∧ 0 < A ∧
      ∀ r R : ℝ, 1 ≤ r → r ≤ R → (r / R) ^ p * q r ≤ A * q R := by
  obtain ⟨δ, hδ, hδ', hgain⟩ := small_exponent hL zero_lt_one
  have hL0 := zero_lt_one.trans hL
  have hp : 0 < L * C / c := by positivity
  let p := (3 - δ) / 2
  refine ⟨p, Real.sqrt (L * C / c), by unfold p; linarith,
    by unfold p; linarith, Real.sqrt_pos.mpr hp, ?_⟩
  intro r R hr hrR
  have hr0 := zero_lt_one.trans_le hr
  have hR0 := hr0.trans_le hrR
  have hn (x : ℝ) (hx : 1 ≤ x) : 0 ≤ B x := by
    have := zero_lt_one.trans_le hx
    exact le_trans (by positivity) (hbound x hx).1
  have hpow : ((r / R) ^ p) ^ 2 = (r / R) ^ 3 * (R / r) ^ δ := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ r / R),
      show p * ((2 : ℕ) : ℝ) = 3 - δ by unfold p; norm_num,
      Real.rpow_sub (by positivity), Real.rpow_ofNat, div_eq_mul_inv,
      ← Real.inv_rpow (by positivity : 0 ≤ r / R), inv_div]
  have hineq := power_growth hb hn hd hδ.le hgain hr hrR
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (hq _ (hr.trans hrR)))
  rw [mul_pow, hpow, mul_pow (Real.sqrt _), Real.sq_sqrt hp.le]
  calc
    _ = ((R / r) ^ δ * (c * r ^ 3 * q r ^ 2)) / (c * R ^ 3) := by field_simp
    _ ≤ ((R / r) ^ δ * B r) / (c * R ^ 3) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hbound _ hr).1 (by positivity)) (by positivity)
    _ ≤ (L * (C * R ^ 3 * q R ^ 2)) / (c * R ^ 3) :=
      div_le_div_of_nonneg_right (hineq.trans
        (mul_le_mul_of_nonneg_left (hbound _ (hr.trans hrR)).2 hL0.le)) (by positivity)
    _ = _ := by field_simp

end UniqueCFT.Dyadic
end

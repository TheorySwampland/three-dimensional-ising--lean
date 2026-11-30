module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecificLimits.Normed

/-! Choice of moment order in the real insertion tail estimate of §7.2. -/

public section

open Filter Asymptotics

namespace NonzeroQFT

private theorem eventually_insertionTail_polynomial_le (D : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      D * (1 + ((n + 1 : ℕ) : ℝ)) ^ (2 * k) *
        Real.log (Real.exp 1 + ((n + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ n := by
  let C := |D| * (3 : ℝ) ^ (2 * k) * (Real.exp 1 + 1)
  have hsmall : (fun n : ℕ => (n : ℝ) ^ (2 * k + 1)) =o[atTop] (fun n => (2 : ℝ) ^ n) :=
    isLittleO_pow_const_const_pow_of_one_lt _ (by norm_num)
  have hbound := (hsmall.const_mul_left C).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hbound] with n hn hn_bound
  have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hbase : 1 + ((n + 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by
    push_cast
    linarith
  have hlog_nonneg : 0 ≤ Real.log (Real.exp 1 + ((n + 1 : ℕ) : ℝ)) := by
    apply Real.log_nonneg
    push_cast
    linarith [Real.exp_pos 1]
  have hlog : Real.log (Real.exp 1 + ((n + 1 : ℕ) : ℝ)) ≤ (Real.exp 1 + 1) * n := by
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    push_cast
    nlinarith [mul_nonneg (Real.exp_nonneg 1) (sub_nonneg.mpr hn_real)]
  calc
    _ ≤ |D| * (3 * (n : ℝ)) ^ (2 * k) * ((Real.exp 1 + 1) * n) := by
      gcongr
      exact le_abs_self D
    _ = C * (n : ℝ) ^ (2 * k + 1) := by
      rw [mul_pow, pow_succ]
      dsimp [C]
      ring
    _ ≤ _ := by
      refine (le_abs_self _).trans ?_
      simpa only [Real.norm_eq_abs, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) _),
        one_mul] using hn_bound

/-- For sufficiently large `q`, the order `⌊exp (q / 16)⌋₊` satisfies the logarithmic
bound and absorbs the fixed polynomial and logarithmic factors into `2 ^ N`. -/
theorem insertionTail_exists_order (D : ℝ) (k : ℕ) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q : ℝ, q₀ ≤ q → ∃ N : ℕ,
      Real.exp (q / 16) ≤ 2 * (N : ℝ) ∧
      Real.log (Real.exp 1 + ((N + 1 : ℕ) : ℝ)) ≤ q / 8 ∧
      D * (1 + ((N + 1 : ℕ) : ℝ)) ^ (2 * k) *
        Real.log (Real.exp 1 + ((N + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ N := by
  let N := fun q : ℝ => ⌊Real.exp (q / 16)⌋₊
  have hExp : Tendsto (fun q : ℝ => Real.exp (q / 16)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num))
  have hN : Tendsto N atTop atTop := tendsto_nat_floor_atTop.comp hExp
  obtain ⟨q₁, hq₁⟩ := eventually_atTop.1
    ((hExp.eventually_ge_atTop (Real.exp 1 + 1)).and
      (hN.eventually (eventually_insertionTail_polynomial_le D k)))
  refine ⟨max 1 q₁, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun q hq => ?_⟩
  obtain ⟨hLarge, hTail⟩ := hq₁ q ((le_max_right _ _).trans hq)
  have hTwo : 2 ≤ Real.exp (q / 16) := by
    linarith [Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 1)]
  have hOrder_pos : 1 ≤ N q := Nat.one_le_floor_iff _ |>.2 (by linarith)
  have hOrder_real : (1 : ℝ) ≤ N q := by exact_mod_cast hOrder_pos
  refine ⟨N q, ?_, ?_, hTail⟩
  · have h := Nat.lt_floor_add_one (Real.exp (q / 16))
    change Real.exp (q / 16) < (N q : ℝ) + 1 at h
    linarith
  · refine (Real.log_le_iff_le_exp (by positivity)).2 ?_
    rw [Nat.cast_add, Nat.cast_one, show q / 8 = q / 16 + q / 16 by ring, Real.exp_add]
    have hFloor : (N q : ℝ) ≤ Real.exp (q / 16) := Nat.floor_le (Real.exp_nonneg _)
    linarith [mul_le_mul_of_nonneg_right hTwo (Real.exp_nonneg (q / 16))]

end NonzeroQFT

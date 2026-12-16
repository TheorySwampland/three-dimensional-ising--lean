module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Continuous spectral windows on the transform interval. On the two
outer ends the middle window is exactly zero. In the short transition
region the linear edge profile still gives the sharp exponential tail,
so no discontinuous projection-valued calculus is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Set
open scoped Real

/-- The target application uses a geometric sequence of cutoffs. -/
def level (n : ℕ) : ℝ := 16 ^ n

/-- The one-sided bound in the modular generator convention. -/
def decay (n : ℕ) : ℝ := Real.exp (-(π * level n))

/-- The spectral parameter corresponding to the negative boundary -16^n. -/
def threshold (n : ℕ) : ℝ := decay n ^ 2 / (1 + decay n ^ 2)

/-- A linear cutoff from one to zero over the next threshold width. -/
def edge (n : ℕ) (s : ℝ) : ℝ := max 0 (min 1 (2 - s / threshold n))

/-- A continuous factor of the cutoff after division by 1 - s. -/
def factor (n : ℕ) (s : ℝ) : ℝ := edge n s / max (1 - s) (1 - 2 * threshold n)

/-- The low frequencies of the logarithmic generator. -/
def middle (n : ℕ) (s : ℝ) : ℝ := 1 - (edge n s + edge n (1 - s))

theorem level_ge (n : ℕ) : 1 ≤ level n := one_le_pow₀ (by norm_num)

theorem level_pos (n : ℕ) : 0 < level n := zero_lt_one.trans_le (level_ge _)

theorem decay_pos (n : ℕ) : 0 < decay n := Real.exp_pos _

theorem decay_le (n : ℕ) : decay n ≤ 1 / 4 := by
  rw [decay, Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  have hp : 3 ≤ π * level n := Real.pi_gt_three.le.trans
    (le_mul_of_one_le_right Real.pi_pos.le (level_ge n))
  exact (by linarith : 4 ≤ π * level n + 1).trans (Real.add_one_le_exp _)

theorem decay_next (n : ℕ) : decay (n + 1) ≤ decay n ^ 2 := by
  rw [decay, decay, ← Real.exp_natCast_mul, Real.exp_le_exp, level, pow_succ]
  push_cast
  unfold level
  nlinarith [show 0 < π * 16 ^ n by positivity]

theorem threshold_pos (n : ℕ) : 0 < threshold n :=
  div_pos (pow_pos (decay_pos n) _) (by positivity)

theorem threshold_le_sq (n : ℕ) : threshold n ≤ decay n ^ 2 :=
  div_le_self (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))

theorem threshold_le (n : ℕ) : threshold n ≤ 1 / 16 := by
  refine (threshold_le_sq n).trans ?_
  nlinarith [decay_pos n, decay_le n]

theorem threshold_next (n : ℕ) : 2 * threshold (n + 1) ≤ threshold n := by
  have h₁ := pow_le_pow_left₀ (decay_pos _).le (decay_next n) 2
  have h₂ : decay n ^ 2 ≤ 1 / 16 := by nlinarith [decay_pos n, decay_le n]
  have h₃ : decay n ^ 2 / 2 ≤ threshold n :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  refine le_trans ?_ h₃
  nlinarith [threshold_le_sq (n + 1), mul_le_mul_of_nonneg_right h₂ (sq_nonneg (decay n))]

@[fun_prop] theorem edge_continuous (n : ℕ) : Continuous (edge n) := by unfold edge; fun_prop

@[fun_prop] theorem factor_continuous (n : ℕ) : Continuous (factor n) := by
  unfold factor
  apply Continuous.div (edge_continuous _) (by fun_prop)
  exact fun _ => (lt_max_of_lt_right (by linarith [threshold_le n])).ne'

@[fun_prop] theorem middle_continuous (n : ℕ) : Continuous (middle n) := by unfold middle; fun_prop

theorem edge_mem (n : ℕ) (s : ℝ) : edge n s ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem edge_one {n : ℕ} {s : ℝ} (hs : s ≤ threshold n) : edge n s = 1 := by
  have h := (div_le_one (threshold_pos n)).mpr hs
  rw [edge, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem edge_zero {n : ℕ} {s : ℝ} (hs : 2 * threshold n ≤ s) : edge n s = 0 := by
  have h := (le_div_iff₀ (threshold_pos n)).mpr hs
  rw [edge, max_eq_left ((min_le_right _ _).trans (by linarith))]

theorem factor_mul (n : ℕ) (s : ℝ) : factor n s * (1 - s) = edge n s := by
  unfold factor
  rcases le_total s (2 * threshold n) with h | h
  · rw [max_eq_left (by linarith), div_mul_cancel₀ _ (by linarith [threshold_le n])]
  · rw [edge_zero h, zero_div, zero_mul]

theorem factor_bound (n : ℕ) (s : ℝ) :
    factor n s * (s - s * s) * factor n s ≤ decay n ^ 2 := by
  by_cases h : 2 * threshold n ≤ s
  · simp only [factor, edge_zero h, zero_div, zero_mul]
    exact sq_nonneg _
  have ht := threshold_pos n
  have hs1 : 0 < 1 - s := by linarith [threshold_le n]
  have hc : edge n s * s ≤ threshold n ∧ edge n s * (1 - threshold n) ≤ 1 - s := by
    rcases le_total s (threshold n) with hle | hle
    · rw [edge_one hle]
      exact ⟨by linarith, by linarith⟩
    have he : edge n s = 2 - s / threshold n := by
      rw [edge, min_eq_right (by linarith [(one_le_div ht).mpr hle]),
        max_eq_right (by linarith [(div_lt_iff₀ ht).mpr (not_le.mp h)])]
    rw [he]
    constructor
    · field_simp
      nlinarith [sq_nonneg (s - threshold n)]
    · field_simp
      nlinarith [threshold_le n]
  have hq : threshold n = decay n ^ 2 * (1 - threshold n) := by
    unfold threshold
    field_simp
    ring
  have h₁ := mul_le_mul_of_nonneg_left hc.1 (edge_mem n s).1
  have h₂ := mul_le_mul_of_nonneg_left hc.2 (sq_nonneg (decay n))
  apply (mul_le_mul_iff_of_pos_right hs1).mp
  calc
    _ = edge n s * (edge n s * s) := by rw [← factor_mul]; ring
    _ ≤ edge n s * threshold n := h₁
    _ = decay n ^ 2 * (edge n s * (1 - threshold n)) := by
      conv_lhs => rhs; rw [hq]
      ring
    _ ≤ _ := h₂

theorem middle_mem (n : ℕ) (s : ℝ) :
    middle n s ∈ Icc (0 : ℝ) 1 := by
  have h := threshold_le n
  have he := edge_mem n s
  have he' := edge_mem n (1 - s)
  unfold middle
  rcases le_total s (1/2) with hl | hl
  · rw [edge_zero (by linarith : 2 * threshold n ≤ 1 - s)]
    exact ⟨by linarith [he.2], by linarith [he.1]⟩
  · rw [edge_zero (by linarith : 2 * threshold n ≤ s)]
    exact ⟨by linarith [he'.2], by linarith [he'.1]⟩

theorem middle_support {n : ℕ} {s : ℝ} (h : middle n s ≠ 0) :
    threshold n < s ∧ threshold n < 1 - s := by
  have ht := threshold_le n
  constructor
  · by_contra! hle
    exact h (by rw [middle, edge_one hle, edge_zero (by linarith : 2 * threshold n ≤ 1 - s),
      add_zero, sub_self])
  · by_contra! hle
    exact h (by rw [middle, edge_one hle, edge_zero (by linarith : 2 * threshold n ≤ s),
      zero_add, sub_self])

theorem middle_next (n : ℕ) (s : ℝ) : middle (n+1) s * middle n s = middle n s := by
  by_cases h : middle n s = 0
  · rw [h, mul_zero]
  obtain ⟨hs, ht⟩ := middle_support h
  rw [middle, edge_zero ((threshold_next n).trans hs.le),
    edge_zero ((threshold_next n).trans ht.le), zero_add, sub_zero, one_mul]

end UniqueCFT.Modular
end

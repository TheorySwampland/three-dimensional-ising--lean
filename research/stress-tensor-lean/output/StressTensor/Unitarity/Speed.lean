module

public import StressTensor.Unitarity.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sharp angular speed in the low primary range. A sum of three
squares relates the Casimir forms at u and Xu. The same identity
retains the null relations at the endpoint. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unitarity.Angular

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Angular E) {d : ℝ}

theorem comm_pair (u : E) :
    ⟪A.Y u,A.Z (A.X u)⟫ - ⟪A.Z u,A.Y (A.X u)⟫ = ‖A.X u‖ ^ 2 := by
  have h : ⟪A.Y (A.Z u) - A.Z (A.Y u),A.X u⟫ = ‖A.X u‖ ^ 2 := by
    rw [A.YZ, real_inner_self_eq_norm_sq]
  rw [inner_sub_left, A.skewY (A.Z u), A.skewZ (A.Y u)] at h
  linarith only [h]

def remainder (u : E) : ℝ :=
  ‖A.X (A.X u) + (4:ℝ) • u‖ ^ 2 +
  ‖(2:ℝ) • A.Y u - A.Z (A.X u)‖ ^ 2 +
  ‖(2:ℝ) • A.Z u + A.Y (A.X u)‖ ^ 2

theorem remainder_nonneg (u : E) : 0 ≤ A.remainder u := by
  unfold remainder
  positivity

theorem sum_of_squares (u : E) :
    A.remainder u = 4 * ⟪A.C u,u⟫ + ⟪A.C (A.X u),A.X u⟫ +
      16 * ‖u‖^2 - 16 * ‖A.X u‖^2 := by
  rw [C_inner, C_inner, remainder, norm_add_sq_real, norm_sub_sq_real, norm_add_sq_real,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_left, A.skewX,
    real_inner_self_eq_norm_sq]
  simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  linarith only [A.comm_pair u]

theorem strict_speed (hp : A.Positive d) (hd : d < 3) {u : E} (hu : u ≠ 0) :
    ‖A.X u‖ < 2 * ‖u‖ := by
  by_contra! h
  have hv : 0 < ‖A.X u‖ := lt_of_lt_of_le (mul_pos zero_lt_two (norm_pos_iff.mpr hu)) h
  have hr := A.remainder_nonneg u
  rw [sum_of_squares, C_inner, C_inner] at hr
  linarith only [A.casimir_lt hp hd hu, A.casimir_lt hp hd (norm_pos_iff.mp hv), hr,
    pow_le_pow_left₀ (mul_nonneg zero_le_two (norm_nonneg _)) h 2]

theorem casimir_le (hp : A.Positive d) (hd : d ≤ 3) (u : E) :
    ⟪A.C u,u⟫ ≤ 6 * ‖u‖^2 := by
  have ht := A.trace_bound hp u
  have hsq := sq_nonneg ‖A.C u - (6:ℝ) • u‖
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 6),
    real_inner_smul_right] at hsq
  linarith only [hsq, ht, mul_nonneg (sub_nonneg.mpr hd) (A.cost_nonneg u)]

theorem speed (hp : A.Positive d) (hd : d ≤ 3) (u : E) :
    ‖A.X u‖ ≤ 2 * ‖u‖ := by
  have hsq : ‖A.X u‖^2 ≤ (2 * ‖u‖)^2 := by
    linarith only [A.remainder_nonneg u, A.sum_of_squares u,
      A.casimir_le hp hd u, A.casimir_le hp hd (A.X u)]
  exact le_of_sq_le_sq hsq (by positivity)

theorem casimir_eq (hp : A.Positive d) (hd : d ≤ 3) {u : E}
    (hu : 2 * ‖u‖ ≤ ‖A.X u‖) : A.C u = (6:ℝ) • u := by
  have hsq := pow_le_pow_left₀ (by positivity) hu 2
  have hc : 6 * ‖u‖^2 ≤ ⟪A.C u,u⟫ := by
    linarith only [A.remainder_nonneg u, A.sum_of_squares u, hsq, A.casimir_le hp hd (A.X u)]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  refine le_antisymm ?_ (sq_nonneg _)
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 6),
    real_inner_smul_right]
  linarith only [hc, A.trace_bound hp u, mul_nonneg (sub_nonneg.mpr hd) (A.cost_nonneg u)]

theorem endpoint (hp : A.Positive d) (hd : d ≤ 3) {u : E}
    (hu : 2 * ‖u‖ ≤ ‖A.X u‖) :
    A.X (A.X u) = -(4:ℝ) • u ∧
      A.Z (A.X u) = (2:ℝ) • A.Y u ∧ A.Y (A.X u) = -(2:ℝ) • A.Z u := by
  have hz : A.remainder u ≤ 0 := by
    linarith only [A.sum_of_squares u, A.casimir_le hp hd u, A.casimir_le hp hd (A.X u),
      pow_le_pow_left₀ (by positivity) hu 2]
  unfold remainder at hz
  have he (a b c : E) (h : ‖a‖^2 + ‖b‖^2 + ‖c‖^2 ≤ 0) : a = 0 ∧ b = 0 ∧ c = 0 :=
    ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith)),
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith)),
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))⟩
  obtain ⟨h₁,h₂,h₃⟩ := he _ _ _ hz
  rw [neg_smul, neg_smul]
  exact ⟨eq_neg_of_add_eq_zero_left h₁, (sub_eq_zero.mp h₂).symm,
    eq_neg_of_add_eq_zero_right h₃⟩

end StressTensor.Unitarity.Angular
end

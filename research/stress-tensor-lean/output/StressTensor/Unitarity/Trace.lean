module

public import StressTensor.Unitarity.Casimir
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Trace over the vector index only. Testing the first descendant Gram
form on three quadratic polynomials in the generators gives an exact
nonnegative expression for 36 times the squared norm minus the squared
Casimir norm. This avoids a decomposition into irreducible modules. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unitarity.Angular

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Angular E) {d : ℝ}

def pair (u v : Row E) : ℝ :=
  ⟪u.1,v.1⟫ + ⟪u.2.1,v.2.1⟫ + ⟪u.2.2,v.2.2⟫

theorem pair_add_right (u v w : Row E) : pair u (v+w) = pair u v + pair u w := by
  simp [pair, inner_add_right]
  ring

theorem pair_add_left (u v w : Row E) : pair (u+v) w = pair u w + pair v w := by
  simp [pair, inner_add_left]
  ring

theorem pair_smul_right (u v : Row E) (c : ℝ) : pair u (c • v) = c * pair u v := by
  simp [pair, real_inner_smul_right]
  ring

theorem pair_self (v : Row E) :
    pair v v = ‖v.1‖^2 + ‖v.2.1‖^2 + ‖v.2.2‖^2 := by
  simp [pair]

theorem pair_nonneg (v : Row E) : 0 ≤ pair v v := by
  rw [pair_self]
  positivity

theorem pair_zero (v : Row E) (hv : pair v v ≤ 0) : v = 0 := by
  have h := (pair_nonneg v).antisymm hv
  rw [pair_self] at h
  exact Prod.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith)))
    (Prod.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith)))
      (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))))

theorem self_adjoint (u v : Row E) : pair (A.L u) v = pair u (A.L v) := by
  simp only [pair, L_apply, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_neg_left, inner_neg_right, A.skewX, A.skewY, A.skewZ]
  ring

theorem pair_L (v : Row E) :
    pair v (A.L v) = 2 * (⟪v.1,A.X v.2.1⟫ + ⟪v.1,A.Y v.2.2⟫ + ⟪v.2.1,A.Z v.2.2⟫) := by
  simp only [pair, L_apply, inner_add_right, inner_sub_right, inner_neg_right]
  rw [real_inner_comm (A.X v.1) v.2.1, real_inner_comm (A.Y v.1) v.2.2,
    real_inner_comm (A.Z v.2.1) v.2.2, A.skewX, A.skewY, A.skewZ]
  ring

theorem C_inner (u : E) :
    ⟪A.C u,u⟫ = ‖A.X u‖^2 + ‖A.Y u‖^2 + ‖A.Z u‖^2 := by
  rw [C, inner_sub_left, inner_sub_left, inner_neg_left, A.skewX, A.skewY, A.skewZ]
  simp only [real_inner_self_eq_norm_sq]
  ring

/-- The Gram form on the three infinitesimal displacements. -/
def Positive (d : ℝ) : Prop :=
  ∀ v : Row E, 0 ≤ d * pair v v + pair v (A.L v)

theorem probe (v : Row E) :
    3 * pair (A.P v) (A.P v) + pair (A.P v) (A.L (A.P v)) =
      pair (A.L (A.P v) + A.P v) (A.M v - (6:ℝ) • v) := by
  rw [add_comm, ← pair_smul_right, ← pair_add_right, shift_three, pair_add_right,
    ← self_adjoint, ← pair_add_left]

/-- The squared test norm summed over the three input coordinates. -/
def cost (u : E) : ℝ :=
  pair (A.P (e₀ u)) (A.P (e₀ u)) + pair (A.P (e₁ u)) (A.P (e₁ u)) +
    pair (A.P (e₂ u)) (A.P (e₂ u))

theorem cost_nonneg (u : E) : 0 ≤ A.cost u :=
  add_nonneg (add_nonneg (pair_nonneg _) (pair_nonneg _)) (pair_nonneg _)

theorem cost_zero {u : E} (h : A.cost u ≤ 0) : (2:ℝ) • A.C u - (6:ℝ) • u = 0 := by
  have h₀ := pair_nonneg (A.P (e₀ u))
  have h₁ := pair_nonneg (A.P (e₁ u))
  have h₂ := pair_nonneg (A.P (e₂ u))
  unfold cost at h
  rw [← trace_P, trace, pair_zero (A.P (e₀ u)) (by linarith),
    pair_zero (A.P (e₁ u)) (by linarith), pair_zero (A.P (e₂ u)) (by linarith)]
  simp

theorem trace_pair (B : Row E → Row E) (u : E) :
    pair (B (e₀ u)) (A.M (e₀ u) - (6:ℝ) • e₀ u) +
      pair (B (e₁ u)) (A.M (e₁ u) - (6:ℝ) • e₁ u) +
      pair (B (e₂ u)) (A.M (e₂ u) - (6:ℝ) • e₂ u) =
      ⟪trace B u,A.C u - (6:ℝ) • u⟫ := by
  simp [trace, pair, M, e₀, e₁, e₂, inner_add_left]

theorem trace_bound (hp : A.Positive d) (u : E) :
    (3-d) * A.cost u ≤ 36 * ‖u‖^2 - ‖A.C u‖^2 := by
  have h (v : Row E) : (3-d) * pair (A.P v) (A.P v) ≤
      pair (A.L (A.P v) + A.P v) (A.M v - (6:ℝ) • v) := by
    rw [← probe]
    linarith only [hp (A.P v)]
  have ht := add_le_add (add_le_add (h (e₀ u)) (h (e₁ u))) (h (e₂ u))
  let B (v : Row E) := A.L (A.P v) + A.P v
  rw [← mul_add, ← mul_add, A.trace_pair B u] at ht
  refine ht.trans_eq ?_
  rw [show trace B u = _ from A.trace_shift_one u, inner_sub_left, inner_neg_left,
    inner_sub_right, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_comm u (A.C u), real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  ring

/-- The endpoint can occur only at energy at least three. -/
theorem casimir_lt (hp : A.Positive d) (hd : d < 3) {u : E} (hu : u ≠ 0) :
    ‖A.X u‖^2 + ‖A.Y u‖^2 + ‖A.Z u‖^2 < 6 * ‖u‖^2 := by
  rw [← C_inner]
  by_contra! h
  have ht := A.trace_bound hp u
  have hsq := sq_nonneg ‖A.C u - (6:ℝ) • u‖
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 6),
    real_inner_smul_right] at hsq
  have hn : (3-d) * A.cost u ≤ 0 := by linarith only [ht, h, hsq]
  have hz := A.cost_zero (nonpos_of_mul_nonpos_right hn (sub_pos.mpr hd))
  have he := congrArg (fun y => ⟪y,u⟫) hz
  simp only [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, inner_zero_left] at he
  linarith only [he, h, sq_pos_of_pos (norm_pos_iff.mpr hu)]

end StressTensor.Unitarity.Angular
end

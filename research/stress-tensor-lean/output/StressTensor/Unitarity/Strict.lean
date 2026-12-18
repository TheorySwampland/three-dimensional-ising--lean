module

public import StressTensor.Unitarity.Speed
import Mathlib.Tactic.Linarith

/-! Strict one-circle speed at arbitrary positive primary energy. Equality
in the two-slot estimate forces two incompatible null relations when the
third coordinate is tested. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unitarity.Angular

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Angular E) {d : ℝ}

theorem null_pair (hp : A.Positive d) (hd : 0 < d) (u v : E)
    (h : d * (‖u‖^2 + ‖v‖^2) + 2 * ⟪u,A.X v⟫ ≤ 0) : A.Y u + A.Z v = 0 := by
  let w := A.Y u + A.Z v
  have hw : ⟪u,A.Y w⟫ + ⟪v,A.Z w⟫ = -‖w‖^2 := by
    rw [← neg_inj, neg_add, ← A.skewY, ← A.skewZ, ← inner_add_left, neg_neg]
    exact real_inner_self_eq_norm_sq w
  have hg := hp (d • u, d • v, w)
  rw [pair_self, pair_L] at hg
  simp only [norm_smul, Real.norm_of_nonneg hd.le, real_inner_smul_left, map_smul,
    real_inner_smul_right] at hg
  suffices hw' : d * ‖w‖^2 ≤ 0 by
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((nonpos_of_mul_nonpos_right hw' hd).antisymm
      (sq_nonneg _)))
  linarith only [hg, congrArg (fun r => d * r) hw, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) h]

theorem strict (hp : A.Positive d) (hd : 0 < d) {u : E} (hu : u ≠ 0) :
    ‖A.X u‖ < d * ‖u‖ := by
  by_contra! h
  have hv := pow_le_pow_left₀ (by positivity) h 2
  have h₁ := A.null_pair hp hd (d • u) (A.X u) (by
    rw [norm_smul, Real.norm_of_nonneg hd.le, real_inner_smul_left,
      real_inner_comm (A.X (A.X u)) u, A.skewX (A.X u),
      real_inner_self_eq_norm_sq]
    linarith only [mul_le_mul_of_nonneg_left hv hd.le])
  have h₂ := A.null_pair hp hd (A.X u) (-(d • u)) (by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hd.le, map_neg, map_smul,
      inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    linarith only [mul_le_mul_of_nonneg_left hv hd.le])
  rw [map_smul, add_comm] at h₁
  rw [map_neg, map_smul, ← sub_eq_add_neg, sub_eq_zero] at h₂
  have hb := A.comm_pair u
  rw [eq_neg_of_add_eq_zero_left h₁, h₂, inner_neg_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hb
  have he := sq_pos_of_pos ((mul_pos hd (norm_pos_iff.mpr hu)).trans_le h)
  linarith only [hb, he, mul_nonneg hd.le (sq_nonneg ‖A.Y u‖),
    mul_nonneg hd.le (sq_nonneg ‖A.Z u‖)]

end StressTensor.Unitarity.Angular
end

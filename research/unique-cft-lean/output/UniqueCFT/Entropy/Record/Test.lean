module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rank-one tests in a classical register

The normalized outer product of two unit vectors need not be positive.
Its pairing with an arbitrary matrix is bounded by the operator norm
divided by the overlap. Registering the same classical label at both
ends preserves this bound.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual

open Matrix WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

variable {U S : Type*}

/-- Insert a unit vector into the block for one classical outcome. -/
def register [DecidableEq S] (s : S) (a : U → ℝ) (i : U × S) : ℝ :=
  if i.2 = s then a i.1 else 0

variable [Fintype U]

theorem register_unit [Fintype S] [DecidableEq S] (s : S) {a : U → ℝ}
    (h : ∑ u, a u ^ 2 = 1) : ∑ i, register s a i ^ 2 = 1 := by
  simp [Fintype.sum_prod_type, register, ite_pow, h]

theorem register_dot [Fintype S] [DecidableEq S] (s : S) (a b : U → ℝ) :
    register s a ⬝ᵥ register s b = a ⬝ᵥ b := by
  simp [dotProduct, Fintype.sum_prod_type, register]

variable [DecidableEq U]

theorem abs_trace_outer_mul_le {a b : U → ℝ}
    (ha : ∑ i, a i ^ 2 = 1) (hb : ∑ i, b i ^ 2 = 1) (X : Matrix U U ℝ) :
    |(vecMulVec a b * X).trace| ≤ ‖X‖ := by
  let u : EuclideanSpace ℝ U := toLp 2 a
  let v : EuclideanSpace ℝ U := toLp 2 b
  have hu : ‖u‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq, one_pow]
    exact ha
  have hv : ‖v‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq, one_pow]
    exact hb
  have he : (vecMulVec a b * X).trace = ⟪v, toEuclideanCLM (n := U) (𝕜 := ℝ) X u⟫ := by
    rw [inner_toEuclideanCLM, trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  rw [he]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hv, one_mul]
  simpa only [l2_opNorm_toEuclideanCLM, hu, mul_one] using
    (toEuclideanCLM (n := U) (𝕜 := ℝ) X).le_opNorm u

omit [DecidableEq U] in
/-- A trace-one matrix supported on one classical block. -/
def registeredPair [DecidableEq S] (s : S) (a b : U → ℝ) : Matrix (U × S) (U × S) ℝ :=
  (a ⬝ᵥ b)⁻¹ • vecMulVec (register s a) (register s b)

omit [DecidableEq U] in
theorem registeredPair_apply [DecidableEq S] (s : S) (a b : U → ℝ)
    (u v : U) (i j : S) :
    registeredPair s a b (u,i) (v,j) =
      if i = s ∧ j = s then (a u * b v) / (a ⬝ᵥ b) else 0 := by
  by_cases hi : i = s <;> by_cases hj : j = s <;>
    simp [registeredPair, vecMulVec_apply, register, hi, hj, div_eq_mul_inv, mul_comm]

theorem registeredPair_test [Fintype S] [DecidableEq S] (s : S) {a b : U → ℝ} {C : ℝ}
    (ha : ∑ i, a i ^ 2 = 1) (hb : ∑ i, b i ^ 2 = 1) (hd : 0 < a ⬝ᵥ b)
    (hc : 1 ≤ C * (a ⬝ᵥ b)) (X : Matrix (U × S) (U × S) ℝ) :
    |(registeredPair s a b * X).trace| ≤ C * ‖X‖ := by
  rw [registeredPair, Matrix.smul_mul, trace_smul, smul_eq_mul, abs_mul,
    abs_of_pos (inv_pos.mpr hd)]
  exact mul_le_mul ((inv_le_iff_one_le_mul₀ hd).mpr hc)
    (abs_trace_outer_mul_le (register_unit s ha) (register_unit s hb) X) (abs_nonneg _)
    ((inv_pos.mpr hd).le.trans ((inv_le_iff_one_le_mul₀ hd).mpr hc))

end UniqueCFT.Entropy.Mutual
end

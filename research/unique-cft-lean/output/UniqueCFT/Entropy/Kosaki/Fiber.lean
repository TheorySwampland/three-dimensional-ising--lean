module

public import UniqueCFT.Entropy.Kosaki.Gram
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Positivity

/-! A finite matrix test acts identically on every external record.
The operator norm does not grow with the number of records. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Matrix WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

/-- Orthogonal sum over exterior records W with interior alphabet U. -/
abbrev FiberSpace (W U : Type*) := PiLp 2 (fun _ : W => EuclideanSpace ℝ U)

namespace Fiber

variable {W U B : Type*} [Fintype W] [Fintype U]

/-- Convert a table of amplitudes to a Hilbert vector. -/
def vector (a : W → U → ℝ) : FiberSpace W U := toLp 2 fun w => toLp 2 (a w)

theorem norm_vector_sq (a : W → U → ℝ) : ‖vector a‖ ^ 2 = ∑ w, ∑ u, (a w u) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun w _ => EuclideanSpace.real_norm_sq_eq _

/-- Reduced density obtained by summing real rank-one matrices. -/
def density (a : W → U → ℝ) : Matrix U U ℝ :=
  ∑ w, vecMulVec (a w) (a w)

omit [Fintype U] in
theorem density_apply (a : W → U → ℝ) (i j : U) :
    density a i j = ∑ w, a w i * a w j := by
  simp only [density, Matrix.sum_apply, vecMulVec_apply]

theorem trace_density (a : W → U → ℝ) : (density a).trace = ‖vector a‖ ^ 2 := by
  rw [norm_vector_sq]
  simp only [density, trace_sum, trace_vecMulVec, dotProduct, sq]

variable [DecidableEq B]

/-- Multiplication by the indicator of one boundary label. -/
def project (U : Type*) [Fintype U] (label : W → B) (b : B) :
    FiberSpace W U →ₗ[ℝ] FiberSpace W U where
  toFun v := toLp 2 fun w => if label w = b then v w else 0
  map_add' v w := by
    apply PiLp.ext
    intro i
    by_cases hi : label i = b <;> simp [hi]
  map_smul' c v := by
    apply PiLp.ext
    intro i
    by_cases hi : label i = b <;> simp [hi]

omit [Fintype W] in
theorem project_apply (label : W → B) (b : B) (v : FiberSpace W U) (w : W) :
    project U label b v w = if label w = b then v w else 0 := rfl

theorem project_symmetric (label : W → B) (b : B) (u v : FiberSpace W U) :
    ⟪project U label b u, v⟫ = ⟪u, project U label b v⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : label w = b <;> simp [project_apply, hw]

omit [Fintype W] in
theorem project_idem (label : W → B) (b : B) (u : FiberSpace W U) :
    project U label b (project U label b u) = project U label b u := by
  apply PiLp.ext
  intro w
  by_cases hw : label w = b <;> simp [project_apply, hw]

variable [DecidableEq U]

/-- The same matrix on each fiber. -/
def act (W : Type*) [Fintype W] (X : Matrix U U ℝ) :
    FiberSpace W U →L[ℝ] FiberSpace W U :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => toLp 2 fun w => toEuclideanCLM (n := U) (𝕜 := ℝ) X (v w)
      map_add' := by
        intro u v
        apply PiLp.ext
        intro w
        simp
      map_smul' := by
        intro c v
        apply PiLp.ext
        intro w
        simp }

theorem act_apply (X : Matrix U U ℝ) (v : FiberSpace W U) (w : W) :
    act W X v w = toEuclideanCLM (n := U) (𝕜 := ℝ) X (v w) := rfl

theorem act_project (label : W → B) (b : B) (X : Matrix U U ℝ) (v : FiberSpace W U) :
    project U label b (act W X v) = act W X (project U label b v) := by
  apply PiLp.ext
  intro w
  by_cases hw : label w = b <;> simp [project_apply, act_apply, hw]

theorem act_norm_le (W : Type*) [Fintype W] (X : Matrix U U ℝ) :
    ‖act W X‖ ≤ ‖X‖ := by
  apply (act W X).opNorm_le_bound (norm_nonneg _)
  intro v
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), PiLp.norm_sq_eq_of_L2, mul_pow,
    PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [act_apply, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (by simpa only [l2_opNorm_toEuclideanCLM] using (toEuclideanCLM (n := U) (𝕜 := ℝ) X).le_opNorm (v w)) _

theorem act_mul (W : Type*) [Fintype W] (X Y : Matrix U U ℝ) :
    act W (X * Y) = (act W X).comp (act W Y) := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro w
  rw [ContinuousLinearMap.comp_apply, act_apply, act_apply, act_apply, map_mul]
  rfl

theorem act_transpose (W : Type*) [Fintype W] (X : Matrix U U ℝ) :
    act W Xᵀ = ContinuousLinearMap.adjoint (act W X) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [act_apply, act_apply, ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose,
    map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem trace_density_mul (a : W → U → ℝ) (X : Matrix U U ℝ) :
    (density a * X).trace = ⟪vector a, act W X (vector a)⟫ := by
  rw [density, Matrix.sum_mul, trace_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [act_apply, inner_toEuclideanCLM, trace_mul_comm, mul_vecMulVec, trace_vecMulVec,
    dotProduct_comm]
  rfl

end Fiber
end UniqueCFT.Entropy.Kosaki
end

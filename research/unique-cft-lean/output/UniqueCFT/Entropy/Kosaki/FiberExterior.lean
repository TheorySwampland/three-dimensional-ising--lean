module

public import UniqueCFT.Entropy.Kosaki.Fiber
import Mathlib.Tactic.Ring

/-! Operators supported on the exterior record commute with arbitrary
interior tests. Interchanging the two coordinates preserves the Hilbert
norm, so no dimension factor appears in the lifted operator norm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki.Fiber

open ContinuousLinearMap Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

variable {W U : Type*} [Fintype W] [Fintype U]

/-- Exchange the visible and exterior coordinates in the counting model. -/
def exchange (W U : Type*) [Fintype W] [Fintype U] :
    FiberSpace W U ≃ₗᵢ[ℝ] FiberSpace U W where
  toFun x := vector (fun u w => x w u)
  invFun x := vector (fun w u => x u w)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change ‖vector (fun (u : U) (w : W) => x w u)‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_vector_sq,
      PiLp.norm_sq_eq_of_L2]
    simp only [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_comm

variable [DecidableEq W]

/-- Apply a single matrix to the exterior coordinate at each interior label. -/
def actExterior (U : Type*) [Fintype U] (Y : Matrix W W ℝ) :
    FiberSpace W U →L[ℝ] FiberSpace W U :=
  (exchange W U).symm.toContinuousLinearMap.comp
    ((act U Y).comp (exchange W U).toContinuousLinearMap)

theorem actExterior_apply (Y : Matrix W W ℝ) (v : FiberSpace W U) (w : W) (u : U) :
    actExterior U Y v w u = ∑ z, Y w z * v z u := rfl

theorem exchange_actExterior (Y : Matrix W W ℝ) (v : FiberSpace W U) :
    exchange W U (actExterior U Y v) = act U Y (exchange W U v) :=
  (exchange W U).apply_symm_apply _

theorem actExterior_norm_le (U : Type*) [Fintype U] (Y : Matrix W W ℝ) :
    ‖actExterior U Y‖ ≤ ‖Y‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [← (exchange W U).norm_map (actExterior U Y v), exchange_actExterior]
  refine ((act U Y).le_opNorm _).trans ?_
  rw [(exchange W U).norm_map]
  exact mul_le_mul_of_nonneg_right (act_norm_le U Y) (norm_nonneg _)

theorem actExterior_adjoint (U : Type*) [Fintype U] (Y : Matrix W W ℝ) :
    adjoint (actExterior U Y) = actExterior U Yᵀ := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℝ
  intro u
  rw [adjoint_inner_right, ← (exchange W U).inner_map_map (actExterior U Y u) v,
    ← (exchange W U).inner_map_map u (actExterior U Yᵀ v),
    exchange_actExterior, exchange_actExterior, act_transpose, adjoint_inner_right]

variable [DecidableEq U]

omit [DecidableEq W] in
theorem act_apply_entry (X : Matrix U U ℝ) (v : FiberSpace W U) (w : W) (u : U) :
    act W X v w u = ∑ z, X u z * v w z := rfl

/-- Commutation is exact before taking any scaling limit. -/
theorem actExterior_act (Y : Matrix W W ℝ) (X : Matrix U U ℝ) :
    Commute (actExterior U Y) (act W X) := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro w
  apply PiLp.ext
  intro u
  change actExterior U Y (act W X v) w u = act W X (actExterior U Y v) w u
  simp only [actExterior_apply, act_apply_entry, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end UniqueCFT.Entropy.Kosaki.Fiber
end

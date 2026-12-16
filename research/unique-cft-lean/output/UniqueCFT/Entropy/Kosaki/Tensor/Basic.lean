module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Algebra.Star.StarProjection
import Mathlib.Tactic.Ring

/-! A real Hilbert tensor product specified by its total family of
elementary tensors. This form applies directly to products of functions
in a concrete probability space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter Set
open scoped RealInnerProductSpace Topology TensorProduct

structure TensorModel (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] where
  pair : E → E → F
  inner_pair : ∀ a b c d, ⟪pair a b, pair c d⟫ = ⟪a,c⟫ * ⟪b,d⟫
  total : (Submodule.span ℝ {z | ∃ a b, z = pair a b}).topologicalClosure = ⊤

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

structure FullCorner [CompleteSpace E] (A : StarSubalgebra ℝ (E →L[ℝ] E)) where
  proj : E →L[ℝ] E
  mem : proj ∈ A
  projection : IsStarProjection proj
  symmetric : ∀ X ∈ A, IsSelfAdjoint (proj * X * proj)
  total : (Submodule.span ℝ {x | ∃ a ∈ A, ∃ y, x = a (proj y)}).topologicalClosure = ⊤

namespace TensorModel

variable (M : TensorModel E F)

theorem ext_pair {x y : F} (h : ∀ a b, ⟪x,M.pair a b⟫ = ⟪y,M.pair a b⟫) : x = y := by
  apply ext_inner_right ℝ
  intro z
  have hz : z ∈ (Submodule.span ℝ {u | ∃ a b, u = M.pair a b}).topologicalClosure := by
    rw [M.total]
    trivial
  refine closure_minimal ?_ (isClosed_eq (show Continuous (fun u => ⟪x,u⟫) by fun_prop)
    (show Continuous (fun u => ⟪y,u⟫) by fun_prop)) hz
  intro u hu
  change ⟪x,u⟫ = ⟪y,u⟫
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a,b,rfl⟩ := hu
    exact h a b
  | zero => simp
  | add _ _ _ _ ha hb => rw [inner_add_right, inner_add_right, ha, hb]
  | smul r _ _ ha => rw [real_inner_smul_right, real_inner_smul_right, ha]

theorem add_left (x x' y : E) : M.pair (x+x') y = M.pair x y + M.pair x' y := by
  apply M.ext_pair
  intro a b
  rw [inner_add_left, M.inner_pair, M.inner_pair, M.inner_pair, inner_add_left, add_mul]

theorem add_right (x y y' : E) : M.pair x (y+y') = M.pair x y + M.pair x y' := by
  apply M.ext_pair
  intro a b
  rw [inner_add_left, M.inner_pair, M.inner_pair, M.inner_pair, inner_add_left, mul_add]

theorem smul_left (r : ℝ) (x y : E) : M.pair (r • x) y = r • M.pair x y := by
  apply M.ext_pair
  intro a b
  rw [real_inner_smul_left, M.inner_pair, M.inner_pair, real_inner_smul_left, mul_assoc]

theorem smul_right (r : ℝ) (x y : E) : M.pair x (r • y) = r • M.pair x y := by
  apply M.ext_pair
  intro a b
  rw [real_inner_smul_left, M.inner_pair, M.inner_pair, real_inner_smul_left, mul_left_comm]

def bilinear : E →ₗ[ℝ] E →ₗ[ℝ] F where
  toFun x := { toFun := M.pair x, map_add' := M.add_right x, map_smul' := fun r y => M.smul_right r x y }
  map_add' x y := LinearMap.ext fun z => M.add_left x y z
  map_smul' r x := LinearMap.ext fun z => M.smul_left r x z

theorem norm_pair (x y : E) : ‖M.pair x y‖ = ‖x‖ * ‖y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [← real_inner_self_eq_norm_sq, M.inner_pair, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, mul_pow]

theorem continuous_left (y : E) : Continuous (fun x => M.pair x y) := by
  let f := M.bilinear.flip y
  exact (f.mkContinuous ‖y‖ (fun x => (M.norm_pair x y).trans (mul_comm _ _) |>.le)).continuous

theorem continuous_right (x : E) : Continuous (M.pair x) :=
  ((M.bilinear x).mkContinuous ‖x‖ (fun y => (M.norm_pair x y).le)).continuous

end TensorModel
end UniqueCFT.Entropy.Kosaki
end


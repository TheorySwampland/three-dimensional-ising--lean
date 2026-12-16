module

public import UniqueCFT.Lattice.Report.Arc.TaylorValue
public import UniqueCFT.Lattice.Report.Arc.TaylorRows

/-! Evaluation of a tensor of bounded linear maps on a tensor of
vectors, over the same finite algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Null TensorProduct
open scoped TensorProduct Classical

variable {A E F : Type} [CommRing A] [Algebra ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def linearAction : A ⊗[ℝ] (E →L[ℝ] F) →ₗ[A] A ⊗[ℝ] E →ₗ[A] A ⊗[ℝ] F :=
  ((LinearMap.baseChangeHom ℝ A E F).comp (ContinuousLinearMap.coeLM ℝ)).liftBaseChange A

theorem linearAction_pure (a : A) (T : E →L[ℝ] F) :
    linearAction (a ⊗ₜ[ℝ] T) = a • T.toLinearMap.baseChange A := by
  rw [linearAction,LinearMap.liftBaseChange_tmul]
  rfl

theorem linearAction_apply (a : A) (T : E →L[ℝ] F) (c : A) (x : E) :
    linearAction (a ⊗ₜ[ℝ] T) (c ⊗ₜ[ℝ] x) = (a*c) ⊗ₜ[ℝ] T x := by
  rw [linearAction_pure,LinearMap.smul_apply,LinearMap.baseChange_tmul,smul_tmul']
  rfl

theorem linearAction_at (u : A ⊗[ℝ] (E →L[ℝ] F)) (x : E) :
    linearAction u (1 ⊗ₜ[ℝ] x) =
      (ContinuousLinearMap.apply ℝ F x).toLinearMap.baseChange A u := by
  induction u using TensorProduct.inductionOn with
  | tmul a T =>
    rw [linearAction_apply,mul_one,LinearMap.baseChange_tmul]
    rfl
  | add u v hu hv => rw [map_add,LinearMap.add_apply,map_add,hu,hv]

variable [FiniteDimensional ℝ A]

theorem taylorMap_eq (b : Base A) (q : A ⊗[ℝ] E) (f : E → E) :
    taylorMap b q f = linearAction (taylorValue b q (fderiv ℝ f)) := by
  simp only [taylorMap,taylorValue,Jet.vector,map_sum,linearAction_pure]

end UniqueCFT.Report.Arc
end

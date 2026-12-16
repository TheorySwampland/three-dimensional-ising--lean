module

public import UniqueCFT.Lattice.Report.Null.Localized
public import UniqueCFT.Lattice.Report.Null.Coefficient
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Evaluation of a localized reading after scalar extension.
The pointwise values still separate the entire extended space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D TensorProduct
open scoped TensorProduct

variable {A Y : Type} [CommRing A] [Algebra ℝ A]

def eval (x : Site → Y) : (A ⊗[ℝ] ↥(localized Y)) →ₗ[A] A :=
  (AlgebraTensorModule.rid ℝ A A).toLinearMap.comp
    (((Probe.value x).comp (localized Y).subtype).baseChange A)

@[simp] theorem eval_tmul (x : Site → Y) (a : A) (f : ↥(localized Y)) :
    eval x (a ⊗ₜ[ℝ] f) = f.val x • a := by
  rw [eval,LinearMap.comp_apply,LinearMap.baseChange_tmul,LinearEquiv.coe_coe,
    AlgebraTensorModule.rid_tmul]
  rfl

theorem eval_coefficient (l : A →ₗ[ℝ] ℝ) (x : Site → Y)
    (f : A ⊗[ℝ] ↥(localized Y)) : l (eval x f) = (coefficient l f).val x := by
  induction f using TensorProduct.inductionOn with
  | tmul a f =>
    rw [eval_tmul,map_smul,coefficient_tmul]
    exact mul_comm _ _
  | add f g hf hg =>
    rw [map_add,map_add,map_add,hf,hg]
    rfl

theorem eval_ext [FiniteDimensional ℝ A] {f g : A ⊗[ℝ] ↥(localized Y)}
    (h : ∀ x, eval x f = eval x g) : f = g := by
  refine sub_eq_zero.mp (coefficient_ext _ fun l => ?_)
  refine Subtype.ext (funext fun x => ?_)
  rw [← eval_coefficient,map_sub,h,sub_self,map_zero]
  rfl

end UniqueCFT.Report.Null
end

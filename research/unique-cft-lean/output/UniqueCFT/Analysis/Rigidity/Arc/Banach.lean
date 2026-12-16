module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! A finite coordinate norm for a finite jet or a jet with values
in any real finite-dimensional space. All choices are local, so
existing norms on the coefficient space are left untouched. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open scoped Classical TensorProduct

section

variable (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

abbrev inducedGroup : NormedAddCommGroup E :=
  NormedAddCommGroup.induced E _ (Module.finBasis ℝ E).equivFun
    (Module.finBasis ℝ E).equivFun.injective

abbrev inducedSpace :
    let _ := inducedGroup E
    NormedSpace ℝ E :=
  NormedSpace.induced ℝ E _ (Module.finBasis ℝ E).equivFun

theorem inducedComplete :
    let _ := inducedGroup E
    CompleteSpace E := by
  let _ := inducedGroup E
  let _ := inducedSpace E
  exact FiniteDimensional.completeSpace ℝ E

end

variable {E F G H : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G] [AddCommGroup H] [Module ℝ H]

private def component (l : H →ₗ[ℝ] ℝ) : E ⊗[ℝ] H →ₗ[ℝ] E :=
  (TensorProduct.rid ℝ E).toLinearMap.comp (l.lTensor E)

private theorem component_map (f : E →ₗ[ℝ] F) (l : H →ₗ[ℝ] ℝ) (x : E ⊗[ℝ] H) :
    component l (f.rTensor H x) = f (component l x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s t => simp [component]
  | add x y hx hy => simp only [map_add,hx,hy]

private theorem recover [FiniteDimensional ℝ H] (x : E ⊗[ℝ] H) :
    let b := Module.finBasis ℝ H
    (∑ i, component (b.coord i) x ⊗ₜ[ℝ] b i) = x := by
  intro b
  induction x using TensorProduct.inductionOn with
  | tmul s t =>
    simp only [component,LinearMap.comp_apply,LinearMap.lTensor_tmul,
      LinearEquiv.coe_coe,TensorProduct.rid_tmul,TensorProduct.smul_tmul,
      ←TensorProduct.tmul_sum]
    exact congrArg (fun z => s ⊗ₜ[ℝ] z) (b.sum_repr t)
  | add x y hx hy =>
    simp only [map_add,TensorProduct.add_tmul,Finset.sum_add_distrib,hx,hy]

theorem tensor_separate [FiniteDimensional ℝ H] {p : E →ₗ[ℝ] F} {d : E →ₗ[ℝ] G}
    (hs : ∀ x, p x = 0 → d x = 0 → x = 0) {t : E ⊗[ℝ] H}
    (hp : p.rTensor H t = 0) (hd : d.rTensor H t = 0) : t = 0 := by
  have hh (l : H →ₗ[ℝ] ℝ) : component l t = 0 := by
    apply hs
    · rw [←component_map,hp,map_zero]
    rw [←component_map,hd,map_zero]
  exact (recover t).symm.trans (by simp only [hh,TensorProduct.zero_tmul,Finset.sum_const_zero])

end UniqueCFT.Rigidity.Arc
end

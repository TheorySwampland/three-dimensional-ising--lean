module

public import UniqueCFT.Lattice.Report.Profile.ManyResult
public import UniqueCFT.Lattice.Report.Profile.PairScheme
public import UniqueCFT.Analysis.Rigidity.Ward.Slots
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap

/-! The stationary many-point kernel with one marking in each slot.
Its domain and output are given the induced real finite-dimensional
norms only while constructing and differentiating the kernel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open Arc Null Rigidity.Profile
open Rigidity.Arc (inducedGroup inducedSpace)
open scoped TensorProduct Classical

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000

variable {E A Y : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup E] [Module ℝ E] [Module A E] [IsScalarTower ℝ A E]
    [FiniteDimensional ℝ E]

def markOutput (A : Type) [CommRing A] [Algebra ℝ A] : Mark A ℝ →ₗ[ℝ] A :=
  (TensorProduct.AlgebraTensorModule.rid ℝ A A).toLinearMap.restrictScalars ℝ

omit [FiniteDimensional ℝ A] in
theorem markOutput_apply (ℓ : Local A Y →ₗ[A] A) (X : Local A Y) :
    markOutput A (meanToMark ℓ X) = ℓ X := by
  simp [markOutput,meanToMark]

def markedKernel (ι : Type*) [Fintype ι] (ℓ : Local A Y →ₗ[A] A) (J : E →ₗ[A] Local A Y)
    (C : E ≃ₗ[A] E) (n : ℕ) : Rigidity.Ward.Kernel ι E A :=
  let _ := inducedGroup E
  let _ := inducedSpace E
  let _ := inducedGroup A
  let _ := inducedSpace A
  let Γ := (C.restrictScalars ℝ).toContinuousLinearEquiv
  fun x v => Rigidity.Profile.kernel (V := ContinuousMultilinearMap ℝ (fun _ : ι => E) A) n
    (manyCoupling (fun _ : ι => Γ) (ContinuousLinearEquiv.refl ℝ A))
    (fun z => many (meanToMark ℓ) (markOutput A) (fun _ => J.restrictScalars ℝ) z) x v

section

variable {ι V W : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem joint_of_differentiable
    {f : Config ι → ContinuousMultilinearMap ℝ (fun _ : ι => V) W}
    {x : Config ι} (hf : DifferentiableAt ℝ f x) :
    Rigidity.Ward.Joint (fun y => ⇑(f y)) x := by
  refine ⟨⟨fun v i y z => (f x).map_update_add v i y z,
    fun v i r y => (f x).map_update_smul v i r y⟩,?_⟩
  intro v
  let T : V →L[ℝ] ℝ →L[ℝ] V := (ContinuousLinearMap.lsmul ℝ ℝ (E := V)).flip
  let g := fun (i : ι) (u : Config ι × (ι → V)) => T (u.2 i)
  have hg (i : ι) : DifferentiableAt ℝ (g i) (x,v) :=
    T.differentiableAt.comp (x,v) (f := fun u : Config ι × (ι → V) => u.2 i)
      ((show (ι → V) →L[ℝ] V from ContinuousLinearMap.proj i).differentiableAt.comp
        (x,v) (f := Prod.snd) differentiableAt_snd)
  have hh := ((hf.comp (x,v) differentiableAt_fst).continuousMultilinearMapCompContinuousLinearMap
    hg).continuousMultilinear_apply_const (fun _ => (1:ℝ))
  simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,g,T,
    ContinuousLinearMap.flip_apply,ContinuousLinearMap.lsmul_apply,one_smul,
    Function.comp_apply] using! hh

end
end UniqueCFT.Report.Profile
end

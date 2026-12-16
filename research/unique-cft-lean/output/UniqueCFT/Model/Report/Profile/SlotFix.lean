module

public import UniqueCFT.Model.Report.Profile.FreeSlot

/-! The free leg and the fixed kernel agree when the new energy
equals three and the incoming vector belongs to the scalar sector. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Null
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (scalarLevel level)
open Rigidity.Arc (inducedGroup inducedSpace inducedComplete)
open Rigidity.Profile
open _root_.UniqueCFT.Report.Profile.Frame (coord transfer input)
open scoped Classical TensorProduct

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {B : Base A}
    {q : A ⊗[ℝ] Space P.menu.A} {T : Arc.Reading B n P.menu.A}
    {hμ : IsSubsequentialScalingLimit ν p mesh μ}
    {hcf : IsConformalField μ Δ} {h : Fixed P D.slot μ n D.positive Δ K}
    {hs : Sound D μ Δ good} {hk : Eligible P D.slot μ K}
    {hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K}
    {hL : Local K R} {hr : R < 1/2} {hn : 1 < n}
    {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "W" => A ⊗[ℝ] (scalarLevel hμ hcf)

variable (G : LevelFamily hμ hcf h hs hk hf hL hr hn B q T) (ℓ : Arc.Local A P.menu.A →ₗ[A] A)

theorem freeSlot_fixed (x : Config ι) (v : ι → W) (i : ι) (y : W) :
    freeSlot G ℓ 3 x v i (scalarIn A hμ hcf y) =
      fixedSlot G ℓ x (Function.update v i y) := by
  let _ := inducedGroup A
  let _ := inducedSpace A
  have h (d : ι → ℝ) (hd : d = fun _ => 3) :
      Rigidity.Profile.kernel (V := ContinuousMultilinearMap ℝ (fun j => Frame A hμ hcf (d j)) A)
        n (slotCoupling G d) (slotTable G ℓ d) x
          (fun j => frameShift A hμ hcf (congrFun hd j).symm
            (scalarIn A hμ hcf (Function.update v i y j))) =
        fixedSlot G ℓ x (Function.update v i y) := by
    subst d
    rfl
  have hd : slotLevel i 3 = fun _ => 3 := by funext j; simp [slotLevel]
  refine Eq.trans ?_ (h _ hd)
  unfold freeSlot
  rw [ContinuousLinearMap.comp_apply, Short.atSlot_apply]
  apply congrArg (Rigidity.Profile.kernel
    (V := ContinuousMultilinearMap ℝ (fun j => Frame A hμ hcf (slotLevel i 3 j)) A)
    n (slotCoupling G (slotLevel i 3)) (slotTable G ℓ (slotLevel i 3)) x)
  funext j
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self]
    rfl
  rw [Function.update_of_ne hj,Function.update_of_ne hj]
  simp only [slotArgs,dite_eq_right hj]

end UniqueCFT.Report.Profile
end

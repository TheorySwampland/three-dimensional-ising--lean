module

public import UniqueCFT.Model.Report.Profile.ScalarKernel
public import UniqueCFT.Lattice.Report.Profile.MarkedScheme
public import UniqueCFT.Analysis.Rigidity.Profile.Short.Slots

/-! The stationary expectation of a configuration with a separately
specified energy at each insertion. -/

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
    {ι : Type*}

local notation "W" => A ⊗[ℝ] (scalarLevel hμ hcf)

local instance (priority := low) slotGroup : NormedAddCommGroup A := inducedGroup A
local instance (priority := low) slotSpace : NormedSpace ℝ A := inducedSpace A

open Arc (meanToMark)

variable [Fintype ι] (G : LevelFamily hμ hcf h hs hk hf hL hr hn B q T)

def slotTable (ℓ : Arc.Local A P.menu.A →ₗ[A] A)
    (d : ι → ℝ) (z : Grid (ι × Fin 3)) :
    ContinuousMultilinearMap ℝ (fun j => Frame A hμ hcf (d j)) A :=
  many (V := fun j => Frame A hμ hcf (d j)) (meanToMark ℓ) (markOutput A)
    (fun j => input G (d j)) z

def slotCoupling (d : ι → ℝ) :
    ContinuousMultilinearMap ℝ (fun j => Frame A hμ hcf (d j)) A ≃L[ℝ]
      ContinuousMultilinearMap ℝ (fun j => Frame A hμ hcf (d j)) A :=
  manyCoupling (V := fun j => Frame A hμ hcf (d j)) (fun j => transfer G (d j))
    (ContinuousLinearEquiv.refl ℝ A)

theorem slotTable_apply (ℓ : Arc.Local A P.menu.A →ₗ[A] A)
    (d : ι → ℝ) (z : Grid (ι × Fin 3)) (v : ∀ j, Frame A hμ hcf (d j)) :
    slotTable G ℓ d z v =
      ℓ (Arc.Far.bundle fun j => shiftA A P.menu.A (placeGrid z j) (input G (d j) (v j))) :=
  markOutput_apply ℓ _

theorem slot_normalized (ℓ : Arc.Local A P.menu.A →ₗ[A] A)
    (d : ι → ℝ) (k : ℕ) (z : Grid (ι × Fin 3)) (v : ∀ j, Frame A hμ hcf (d j)) :
    normalized (slotCoupling G d) (slotTable G ℓ d) k z v =
      ℓ (Arc.Far.bundle fun j => shiftA A P.menu.A (placeGrid z j)
        (input G (d j) (((transfer G (d j)).symm.toContinuousLinearMap^k) (v j)))) := by
  have hr : (ContinuousLinearEquiv.refl ℝ A).toContinuousLinearMap = 1 := rfl
  unfold normalized slotCoupling
  rw [manyCoupling_iterate_inv,hr,one_pow,one_apply_eq_self,slotTable_apply]

theorem critical_slots [DecidableEq ι] [Nontrivial ι]
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A} {ψ : P.menu.A → P.menu.A}
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (hp : Resampling.RegularEnergy w a q) (ht : T.Matches D q) (ho : Odd n)
    (hℓ : StationaryLaw B w a q (Arc.Posterior.reverse w a q T) P.menu.flip ψ ℓ)
    (d : ι → ℝ) :
    Scheme (V := ContinuousMultilinearMap ℝ (fun j => Frame A hμ hcf (d j)) A)
      n (separation ι) (slotCoupling G d) (slotTable G ℓ d) := by
  refine critical_many_scheme (H := ℝ) (L := meanToMark ℓ) (π := markOutput A)
    (V := fun j => Frame A hμ hcf (d j)) (J := fun j => input G (d j))
    (X := fun j => transfer G (d j)) (F := ContinuousLinearEquiv.refl ℝ A)
    G hq hp ht ho (Arc.MeanContinuous.scalar hℓ.continuous) ?_ ?_ (fun j => Frame.right G (d j))
  · intro X hX
    rw [meanToMark,LinearMap.comp_apply,hℓ.kill X hX,map_zero]
  intro X
  rw [markOutput_apply,markOutput_apply,hℓ.invariant]
  rfl

end UniqueCFT.Report.Profile
end

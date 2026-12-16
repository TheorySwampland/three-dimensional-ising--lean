module

public import UniqueCFT.Model.Report.Profile.SlotChannel
public import UniqueCFT.Analysis.Rigidity.Ward.Regulated

/-! Reading the three projections of the short-distance expansion in
the physical coordinates of the retained scalar insertions. -/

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

local instance (priority := low) slotProjGroup : NormedAddCommGroup A := inducedGroup A
local instance (priority := low) slotProjSpace : NormedSpace ℝ A := inducedSpace A

local instance (priority := low) slotProjComplete : CompleteSpace A := inducedComplete A
local instance (priority := low) slotFrameComplete (e : ℝ) : CompleteSpace (Frame A hμ hcf e) :=
  FiniteDimensional.completeSpace ℝ _

open Short (free fixed binary)
open Rigidity.Ward (extendSlots)
open Arc (meanToMark)

local notation "V₃" => Frame A hμ hcf 3

variable [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (G : LevelFamily hμ hcf h hs hk hf hL hr hn B q T)
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A} {ψ : P.menu.A → P.menu.A}
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (hp : Resampling.RegularEnergy w a q) (ht : T.Matches D q) (ho : Odd n)
    (hℓ : StationaryLaw B w a q (Arc.Posterior.reverse w a q T) P.menu.flip ψ ℓ)

theorem slot_constant (x : Config (Option ι)) (v : ι → W) (w' : W) :
    (fixed (V := fun _ : Option ι => V₃)
      (A := fun _ => transfer G 3) (F := ContinuousLinearEquiv.refl ℝ A)
      (critical_slots G hq hp ht ho hℓ (fun _ : Option ι => 3))
      (fun j => scalarIn A hμ hcf (extendSlots v w' j))).value x =
        fixedSlot G ℓ x (extendSlots v w') := rfl

theorem slot_term (i : ι) (e : ℝ) (x : Config ι) (z : Vector) (v : ι → W) (w' : W) :
    (free (V := fun j => Frame A hμ hcf (slotLevel i e j))
      (A := fun j => transfer G (slotLevel i e j)) (F := ContinuousLinearEquiv.refl ℝ A)
      (critical_slots G hq hp ht ho hℓ (slotLevel i e)) (slotArgs i e v) i).value x
        ((binary (U := transfer G 3) (T := transfer G 3) (F := transfer G (slotLevel i e i))
          (slot_pair G hq hp ht ho i e)
          (scalarIn A hμ hcf (v i)) (scalarIn A hμ hcf w')).value z) =
      freeSlot G ℓ e x v i
        (channelKernel G e z (scalarIn A hμ hcf (v i)) (scalarIn A hμ hcf w')) := by
  exact congrArg
    ((free (V := fun j => Frame A hμ hcf (slotLevel i e j))
      (A := fun j => transfer G (slotLevel i e j)) (F := ContinuousLinearEquiv.refl ℝ A)
      (critical_slots G hq hp ht ho hℓ (slotLevel i e)) (slotArgs i e v) i).value x)
    (slot_binary G i e z (scalarIn A hμ hcf (v i)) (scalarIn A hμ hcf w'))

end UniqueCFT.Report.Profile
end

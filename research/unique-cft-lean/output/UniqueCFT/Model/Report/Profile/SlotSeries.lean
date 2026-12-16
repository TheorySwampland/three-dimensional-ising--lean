module

public import UniqueCFT.Model.Report.Profile.SlotProjection
public import UniqueCFT.Model.Report.Null.ArcGap
public import UniqueCFT.Lattice.Report.Profile.Short

/-! Apply the lattice expansion to the actual stationary law and all
its lifted spectral levels. The truncation is uniform in the separated
compact set and the tested scalar arguments. -/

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

local notation "W₃" => A ⊗[ℝ] (scalarLevel hμ hcf)

local instance (priority := low) slotSeriesGroup : NormedAddCommGroup A := inducedGroup A
local instance (priority := low) slotSeriesSpace : NormedSpace ℝ A := inducedSpace A

local instance (priority := low) slotSeriesComplete : CompleteSpace A := inducedComplete A
local instance (priority := low) slotSeriesFrameComplete (e : ℝ) : CompleteSpace (Frame A hμ hcf e) :=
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

include hq hp ht ho hℓ

theorem slot_series (i : ι) (m : ℕ) :
    ∃ F : Finset ℝ, ∀ T : Finset ℝ, F ⊆ T →
      ∀ S : Set (Config ι), IsCompact S → S ⊆ (separation ι).region →
      ∀ (v : ι → W₃) (y : W₃),
      ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ x ∈ S, ∀ s : Vector, 0 < ‖s‖ → ‖s‖ < r →
        ‖fixedSlot G ℓ (extend x (place x i+s)) (extendSlots v y) -
          ∑ e ∈ T, freeSlot G ℓ e x v i
            (channelKernel G e s (scalarIn A hμ hcf (v i)) (scalarIn A hμ hcf y))‖ ≤
              C*‖s‖^m := by
  have hz (X : Arc.Local A P.menu.A) (hX : X ∈ Resampling.extended B w a q) :
      meanToMark ℓ X = 0 := by
    rw [meanToMark,LinearMap.comp_apply,hℓ.kill X hX,map_zero]
  obtain ⟨F,hF⟩ := short_expansion (B := A) (H := ℝ) (Z := A) (Y := P.menu.A)
    (b := n) (V := fun _ : Option ι => V₃) (L := meanToMark ℓ) (D := markOutput A)
    (E := fun e => ↥(level hcf.1 e)) (U := fun e => (G.marker e).L)
    (M := fun e => (G.marker e).M) (π := fun e => (slotCoord A hμ hcf i e).toLinearMap)
    (A := fun _ => transfer G 3) (J := fun _ => input G 3)
    (W := fun e j => Frame A hμ hcf (slotLevel i e j))
    (X := fun e j => transfer G (slotLevel i e j))
    (P := fun e j => input G (slotLevel i e j)) i
    (critical_slots G hq hp ht ho hℓ (fun _ : Option ι => 3))
    (fun e => critical_slots G hq hp ht ho hℓ (slotLevel i e))
    (slot_pair G hq hp ht ho i) (Arc.MeanContinuous.scalar hℓ.continuous)
    hz hp (G.spectrum hq hp) G.continuous (slotInput G i) m
  refine ⟨F,fun T hT S hS hδ v y => ?_⟩
  obtain ⟨r,C,hr,hC,h⟩ := hF T hT S hS hδ
    (fun j => scalarIn A hμ hcf (extendSlots v y j)) (fun e => slotArgs i e v)
    (fun e j hj k => slot_back G i e v j hj k)
  refine ⟨r,C,hr,hC,fun x hx s hs hs' => ?_⟩
  have he := Finset.sum_congr (show T = T from rfl)
    (fun e _ => slot_term G hq hp ht ho hℓ i e x s v y)
  rw [← he,← slot_constant G hq hp ht ho hℓ]
  exact h x hx s hs hs'

end UniqueCFT.Report.Profile
end

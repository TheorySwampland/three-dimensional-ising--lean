module

public import UniqueCFT.Model.Report.Profile.ChannelLevel
public import UniqueCFT.Model.Report.Profile.ScalarKernel
public import UniqueCFT.Analysis.Rigidity.Ward.Nearby
public import UniqueCFT.Analysis.Rigidity.Profile.Short.Evaluation

/-! Contract the two incoming legs only after assigning the scaling
operator to the full bilinear channel. This retains the entire
nilpotent part of its discrete dilation law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Null Spatial
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (scalarLevel)
open Rigidity.Arc (inducedGroup inducedSpace inducedComplete)
open Rigidity.Profile (Config separation radialCut radialCut_cutoff)
open Rigidity.Ward (Kernel Position Traces annulus RegularKernel Slots LocalExpansion nearby Contact Flux)
open scoped Classical TensorProduct

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Lift.Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {B : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B] {c : Base B}
    {q : B ⊗[ℝ] Space P.menu.A}
    {hμ : IsSubsequentialScalingLimit ν p mesh μ}
    {hcf : IsConformalField μ Δ} {h : Fixed P D.slot μ n D.positive Δ K}
    {hs : Sound D μ Δ good} {hk : Eligible P D.slot μ K}
    {hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K}
    {hL : Lift.Local K R} {hr : R < 1/2} {hn : 1 < n}
    (G : LevelFamily hμ hcf h hs hk hf hL hr hn c q (Arc.report c D q))
    (hq : Resampling.realPart c q = encoded P μ K w a)
    (hc : Resampling.RegularEnergy w a q) (ho : Odd n)

local notation "W₀" => B ⊗[ℝ] (scalarLevel hμ hcf)
local notation "E" => Frame B hμ hcf 3

variable (V : Arc.Local B P.menu.A) (inserted : B ⊗[ℝ] ↥(scalarLevel hμ hcf))
    (hV : Frame.output G 3 V = scalarIn B hμ hcf inserted)
    {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype ι] [DecidableEq ι] [Nontrivial ι]

def collisionSlot (u y : E) (U : ∀ d : ℝ, Config ι → Frame B hμ hcf d →L[ℝ] X)
    (d : ℝ) (x : Config ι) :
    (E →L[ℝ] E →L[ℝ] Frame B hμ hcf d) →L[ℝ] X :=
  (U d x).comp (Rigidity.Profile.Short.atPair u y)

include hq hc ho in
theorem contact_expansion {S : Set (Config ι)} (hS : IsCompact S)
    (hδ : S ⊆ (separation ι).region) {K₁ : Rigidity.Ward.Kernel (Option ι) W₀ X}
    (hK : RegularKernel K₁) (s : Finset ℝ) (v : ι → W₀) (i : ι)
    (U : ∀ d : ℝ, Config ι → Frame B hμ hcf d →L[ℝ] X)
    (he : ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ x ∈ S, ∀ z : Position, 0 < ‖z‖ → ‖z‖ < ε →
      ‖nearby K₁ inserted v i x z - ∑ d ∈ s, U d x
        (channelKernel G d z (scalarIn B hμ hcf (v i)) (Frame.output G 3 V))‖ ≤ C) :
    LocalExpansion (W := fun d : ↥s => E →L[ℝ] E →L[ℝ] Frame B hμ hcf d.val) S (nearby K₁ inserted v i)
      (fun d : ↥s => collisionSlot (scalarIn B hμ hcf (v i)) (Frame.output G 3 V) U d.val)
      (fun d : ↥s => channelKernel G d.val) := by
  refine LocalExpansion.of_uniform (W := fun d : ↥s => E →L[ℝ] E →L[ℝ] Frame B hμ hcf d.val)
    (Z := fun d : ↥s => channelKernel G d.val) (K := K₁) hS hδ hK
    (fun d => channel_continuous G hq hc (Arc.report_matches c D q) ho d.val) ?_
  obtain ⟨ε,C,hε,hC,hh⟩ := he
  refine ⟨ε,C,hε,hC,fun x hx z hz hz' => ?_⟩
  have ht := hh x hx z hz hz'
  rw [←Finset.sum_coe_sort] at ht
  exact ht

end UniqueCFT.Report.Profile
end

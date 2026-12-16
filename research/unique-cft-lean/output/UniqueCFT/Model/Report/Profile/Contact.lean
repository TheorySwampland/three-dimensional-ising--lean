module

public import UniqueCFT.Model.Report.Profile.ContactTrace
public import UniqueCFT.Model.Report.Profile.ContactExpansion
public import UniqueCFT.Model.Report.Profile.ChannelRatio
public import UniqueCFT.Model.Report.Profile.FrameEven

/-! The two terms of the contact have the same scalar channel.
The scale-six product selects energy three for the radial moment
and energy two for the odd moment. The latter cancels by inversion. -/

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
    (M : MenuAction Cube.action P.menu)
    (hspin : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hact : ∀ g, (Cube.action.relabel M.act g).SymmetricRing w q)

local notation "W" => B ⊗[ℝ] (scalarLevel hμ hcf)
local notation "E" => Frame B hμ hcf 3

variable (V : Arc.Local B P.menu.A) (inserted : B ⊗[ℝ] ↥(scalarLevel hμ hcf))
    (hV : Frame.output G 3 V = scalarIn B hμ hcf inserted)
    {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Fintype ι] [DecidableEq ι] [Nontrivial ι]

include hq hc ho hspin hact hV

theorem contact_of_short {S : Set (Config ι)} (hS : IsCompact S)
    (hδ : S ⊆ (separation ι).region)
    {K₀ : Rigidity.Ward.Kernel ι W X} {K₁ : Rigidity.Ward.Kernel (Option ι) W X}
    (hK : RegularKernel K₁) (s : Finset ℝ) (h₃ : 3 ∈ s) (v : ι → W) (i : ι)
    (U : ∀ d : ℝ, Config ι → Frame B hμ hcf d →L[ℝ] X)
    (hU : ∀ x ∈ S, ∀ y, U 3 x (scalarIn B hμ hcf y) = K₀ x (Function.update v i y))
    (he : ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ x ∈ S, ∀ z : Position, 0 < ‖z‖ → ‖z‖ < ε →
      ‖nearby K₁ inserted v i x z - ∑ d ∈ s, U d x
        (channelKernel G d z (scalarIn B hμ hcf (v i)) (Frame.output G 3 V))‖ ≤ C) :
    let _ := inducedGroup W
    let _ := inducedSpace W
    (∀ x ∈ S, Slots K₀ x) → ∀ D₀ J₀ : W →L[ℝ] W,
      Flux D₀ (annulus radialCut (scalarKernel G V)) J₀ →
      Contact S radialCut (n:ℝ)⁻¹ D₀ J₀ (annulus radialCut (scalarKernel G V)) K₀ K₁ inserted v i := by
  let _ := inducedGroup W
  let _ := inducedSpace W
  let _ := inducedComplete W
  have : ∀ d : ↥s, CompleteSpace (Frame B hμ hcf d.val) :=
    fun _ => FiniteDimensional.completeSpace ℝ _
  intro _ _ hg D₀ J₀ hj
  have ht := Arc.report_matches c D q
  have hh := contact_expansion G hq hc ho V inserted hS hδ hK s v i U he
  refine hh.contact (actualChannels G hq hc ht ho s h₃) hS radialCut_cutoff
    Rigidity.Ward.radialCut_test hg hj ?_ ?_
  · intro x hx
    exact contact_trace G hq hc ho M hspin hact V inserted hV x v i (U 3 x) (hU x hx)
      (fun _ _ => rfl)
  intro d hd x _ z
  have hy : ∀ g, Frame.motion g (Frame.output G 3 V) = Frame.output G 3 V := by
    rw [hV]
    exact scalarIn_motion B hμ hcf inserted
  exact congrArg (U d.val x) (Frame.critical_even_le G hq hc ho M hspin hact
    (actualChannels_ratio G hq hc ht ho s h₃ d hd).le _ _
    (scalarIn_motion B hμ hcf (v i)) hy z)

end UniqueCFT.Report.Profile
end

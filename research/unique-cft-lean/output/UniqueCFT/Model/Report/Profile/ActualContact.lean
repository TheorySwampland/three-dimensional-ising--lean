module

public import UniqueCFT.Model.Report.Profile.ContactMark
public import UniqueCFT.Model.Report.Profile.SlotExpansion

/-! Contact values and boundary terms at arbitrary arity for the
actual stationary marking and its centered scalar insertion. -/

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


variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {ℓ : Arc.Local B P.menu.A →ₗ[B] B}
    (hℓ : StationaryLaw c w a q (Arc.Posterior.reverse w a q (Arc.report c D q))
      P.menu.flip (M.act Cube.negative) ℓ)
    (V : Arc.Local B P.menu.A)
    (hflip : V = (tableSpin P.menu.flip).baseChange B V)
    (hG : ∀ g, V = (Cube.action.reading M.act g).baseChange B V)

include hq hc ho hspin hact hℓ hflip hG

theorem actual_contact :
    let _ := inducedGroup W
    let _ := inducedSpace W
    let _ := inducedGroup B
    let _ := inducedSpace B
    ∀ D₀ S : W →L[ℝ] W, Flux D₀ (annulus radialCut (scalarKernel G V)) S →
      ∀ T : Set (Config ι), IsCompact T → T ⊆ (separation ι).region →
      ∀ v i, Contact T radialCut (n:ℝ)⁻¹ D₀ S (annulus radialCut (scalarKernel G V))
        (markedKernel ι ℓ G.pairSection G.pairTransfer n)
        (markedKernel (Option ι) ℓ G.pairSection G.pairTransfer n)
        (levelProject hμ hcf B 3 ((G.marker 3).L V)) v i :=
  contact_marked G hq hc ho M hspin hact hℓ V hflip hG
    (fun i : ι => slot_expansion G M hq hc ho hspin hact hℓ i 0)

end UniqueCFT.Report.Profile
end

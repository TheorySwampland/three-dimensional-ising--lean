module

public import UniqueCFT.Model.Report.Profile.ScalarShell
public import UniqueCFT.Model.Report.Profile.ScalarValue
public import UniqueCFT.Model.Report.Profile.FrameShell
public import UniqueCFT.Analysis.Rigidity.Ward.BoundaryControl

/-! Integrating the unprojected level-three collision channel over
a radial shell yields the physical scalar flux in the chosen slot. -/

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
    [DecidableEq ι]

include hq hc ho hspin hact inserted hV

theorem contact_trace {K₀ : Rigidity.Ward.Kernel ι W X}
    (x : Config ι) (v : ι → W) (i : ι) (H : E →L[ℝ] X)
    (hh : ∀ y, H (scalarIn B hμ hcf y) = K₀ x (Function.update v i y))
    {f : Position → X}
    (he : ∀ z, z ≠ 0 → f z =
      H (threeKernel G z (scalarIn B hμ hcf (v i)) (Frame.output G 3 V))) :
    let _ := inducedGroup W
    let _ := inducedSpace W
    Traces radialCut (annulus radialCut (scalarKernel G V)) K₀ x v i f := by
  let _ := inducedGroup W
  let _ := inducedSpace W
  let _ := inducedComplete W
  have := FiniteDimensional.completeSpace ℝ E
  let g := fun z => ((threeKernel G z).flip (Frame.output G 3 V)).comp (scalarIn B hμ hcf)
  have hg : ContinuousOn g {z | z ≠ 0} :=
    legKernel_continuous G hq hc (Arc.report_matches c D q) ho V
  have hy : ∀ d, Frame.motion d (Frame.output G 3 V) = Frame.output G 3 V := by
    rw [hV]
    exact scalarIn_motion B hμ hcf _
  refine Rigidity.Ward.traces_projected (P := scalarOut B hμ hcf)
    (I := scalarIn B hμ hcf) (g := g) radialCut_cutoff hg ?_ hh he
  intro t
  exact scalar_shell B hμ hcf _
    (Frame.critical_shell G hq hc ho M hspin hact _ _ (scalarIn_motion B hμ hcf (v i)) hy t)

end UniqueCFT.Report.Profile
end

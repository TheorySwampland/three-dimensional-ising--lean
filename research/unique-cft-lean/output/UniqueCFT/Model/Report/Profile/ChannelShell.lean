module

public import UniqueCFT.Model.Report.Profile.ChannelLeg
public import UniqueCFT.Model.Report.Profile.FrameShell
public import UniqueCFT.Model.Report.Profile.ScalarShell

/-! The shell of the actual level-three insertion lies in the
cubic scalar sector. The insertion may have a nontrivial lift on
the table, but its marked output is precisely the scalar inclusion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Null
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (scalarLevel)
open Rigidity.Arc (inducedGroup inducedSpace inducedComplete)
open Rigidity.Profile (coupling separation radialCut)
open Rigidity.Ward (Channels Position WardLaw Joint Flux annulus projected TripleExpansion pairAt)
open _root_.UniqueCFT.Report.Profile.Frame (coord transfer output)
open scoped Classical TensorProduct RealInnerProductSpace

set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {B : Base A}
    {q : A ⊗[ℝ] Space P.menu.A}
    {hμ : IsSubsequentialScalingLimit ν p mesh μ}
    {hcf : IsConformalField μ Δ} {h : Fixed P D.slot μ n D.positive Δ K}
    {hs : Sound D μ Δ good} {hk : Eligible P D.slot μ K}
    {hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K}
    {hL : Local K R} {hr : R < 1/2} {hn : 1 < n}
    (G : LevelFamily hμ hcf h hs hk hf hL hr hn B q (Arc.report B D q))
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (hc : Resampling.RegularEnergy w a q) (ho : Odd n)

    (M : Spatial.MenuAction Spatial.Cube.action P.menu)
    (hspin : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hact : ∀ g, (Spatial.Cube.action.relabel M.act g).SymmetricRing w q)
    (V : Arc.Local A P.menu.A)
    (hv : V = (tableSpin P.menu.flip).baseChange A V)
    (hg : ∀ g, V = (Spatial.Cube.action.reading M.act g).baseChange A V)

local notation "V₃" => Frame A hμ hcf 3
local notation "S₃" => A ⊗[ℝ] (scalarLevel hμ hcf)

open Rigidity.Profile.Short (atPair)
open MeasureTheory

include hq hc ho hspin hact hv hg

theorem leg_included :
    output G 3 V = scalarIn A hμ hcf (legMark G V) :=
  output_scalar G M ho hc hspin hact
    (critical_solved hq hc (Arc.report_matches B D q) ho hs hk hf) V hv hg

theorem channel_shell (v : S₃) (t : ℝ) :
    scalarIn A hμ hcf (scalarOut A hμ hcf
      (annulus radialCut (fun z => legKernel G V z v) t)) =
      annulus radialCut (fun z => legKernel G V z v) t := by
  apply scalar_shell A hμ hcf
  have hi (g) : Frame.motion g (output G 3 V) = output G 3 V := by
    rw [leg_included G hq hc ho M hspin hact V hv hg]
    exact scalarIn_motion A hμ hcf _ _
  exact Frame.critical_shell G hq hc ho M hspin hact
    (scalarIn A hμ hcf v) (output G 3 V) (scalarIn_motion A hμ hcf v) hi t

end UniqueCFT.Report.Profile
end

module

public import UniqueCFT.Model.Report.Spatial.ArcStationary
public import UniqueCFT.Model.Report.Profile.ActualContact

/-! Each collision of the differentiated density with a marked
scalar point has the actual radial contact used in Ward ascent. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Spatial Arc
open _root_.UniqueCFT.Radial (scalarLevel)
open Rigidity.Arc (inducedGroup inducedSpace)
open Rigidity.Profile (Config separation radialCut)
open Rigidity.Ward (Flux Contact annulus)
open Profile (markedKernel scalarKernel)
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {U : Set LawProfile} {x : LawProfile}
    {C : Chart P n w a D.slot g U} (L : CubeChart D C x)
    {mesh : ℕ → ℝ} {R : ℝ}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh L.state.μ)
    (hcf : IsConformalField L.state.μ L.state.Δ)
    (hL : Lift.Local L.state.K R) (hr : R < 1/2)
    {B : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    (c : Base B) (z : B ⊗[ℝ] L.germ.Base)
    (hz : coefficient c.residue.toLinearMap z = 0)
    (G : L.ArcFamily hμ hcf hL hr c z)
    {ℓ : Local B P.menu.A →ₗ[B] B} (hℓ : L.ArcLaw c z ℓ)
    (V : Local B P.menu.A)
    (hflip : V = (tableSpin P.menu.flip).baseChange B V)
    (hG : ∀ g, V = (Cube.action.reading L.action.act g).baseChange B V)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

local notation "W" => B ⊗[ℝ] (scalarLevel hμ hcf)

include hz hℓ hflip hG

theorem arc_contact :
    let _ := inducedGroup W
    let _ := inducedSpace W
    let _ := inducedGroup B
    let _ := inducedSpace B
    ∀ D₀ S : W →L[ℝ] W, Flux D₀ (annulus radialCut (scalarKernel G V)) S →
      ∀ T : Set (Config ι), IsCompact T → T ⊆ (separation ι).region →
      ∀ v i, Contact T radialCut (n:ℝ)⁻¹ D₀ S (annulus radialCut (scalarKernel G V))
        (markedKernel ι ℓ G.pairSection G.pairTransfer n)
        (markedKernel (Option ι) ℓ G.pairSection G.pairTransfer n)
        (levelProject hμ hcf B 3 ((G.marker 3).L V)) v i := by
  obtain ⟨_,he,hs,hc⟩ := L.arc_admissible c z
  exact Profile.actual_contact G (L.arc_code c z hz) he L.spectral.odd L.action hs hc hℓ V hflip hG

end UniqueCFT.Report.Radial.CubeChart
end

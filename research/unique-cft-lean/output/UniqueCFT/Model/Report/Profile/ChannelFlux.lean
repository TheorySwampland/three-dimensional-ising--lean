module

public import UniqueCFT.Model.Report.Profile.ChannelShell
public import UniqueCFT.Model.Report.Spatial.ArcGram
public import UniqueCFT.Model.Report.Null.PairOrder
public import UniqueCFT.Lattice.Report.Profile.WardFor
public import UniqueCFT.Lattice.Report.Arc.MarkedFixed

/-! The one-leg Ward flux in the actual lower coefficient algebra.
Its scalar pairing is nondegenerate by the true two-point response,
and the common shell is fixed before insertion into the Ward law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Null Spatial
open _root_.UniqueCFT.Radial (scalarLevel)
open Rigidity.Arc (inducedGroup inducedSpace inducedComplete)
open Rigidity.Profile (coupling separation radialCut)
open Rigidity.Ward (Position WardLaw Joint Flux annulus generator)
open scoped Classical TensorProduct RealInnerProductSpace

set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {U : Set LawProfile} {x : LawProfile}
    {C : Chart P n w a D.slot g U} (L : CubeChart D C x)
    {mesh : ℕ → ℝ} {R : ℝ}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh L.state.μ)
    (hcf : IsConformalField L.state.μ L.state.Δ)
    (hL : Local L.state.K R) (hr : R < 1/2)
    (hu : L.state.PosteriorUnique)
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (b : Base A) (z : A ⊗[ℝ] L.germ.Base) (hz : coefficient b.residue.toLinearMap z = 0)
    (G : L.ArcFamily hμ hcf hL hr b z) {ℓ : Arc.Local A P.menu.A →ₗ[A] A}
    (hℓ : L.ArcLaw b z ℓ) (V : Arc.Local A P.menu.A)
    (hv : V = (tableSpin P.menu.flip).baseChange A V)
    (hg : ∀ g, V = (Cube.action.reading L.action.act g).baseChange A V)

local notation "S₃" => A ⊗[ℝ] (scalarLevel hμ hcf)
local notation "K₂" => Profile.markedKernel (Fin 2) ℓ G.pairSection G.pairTransfer n
local notation "K₃" => Profile.markedKernel (Option (Fin 2)) ℓ G.pairSection G.pairTransfer n

include hu hz hℓ hv hg in
theorem channel_flux (hex : Profile.legExpansion G V K₂ K₃) {m : ℕ}
    (h₂ : Profile.WardFor (Real.log n) m G.scalarStep K₂)
    (h₃ : Profile.WardFor (Real.log n) m G.scalarStep K₃)
    (hw : Profile.legMark G V = (n:A)^3 • G.pairTransfer (Profile.legMark G V)) :
    let _ := inducedGroup S₃
    let _ := inducedSpace S₃
    ∃ S, Flux (generator (Real.log n) m
      (Arc.markedStep (H := ↥(scalarLevel hμ hcf)) n G.pairTransfer.toLinearMap))
      (annulus radialCut (Profile.scalarKernel G V)) S := by
  let _ := inducedGroup S₃
  let _ := inducedSpace S₃
  let _ := inducedComplete S₃
  let _ := inducedGroup A
  let _ := inducedSpace A
  let _ := inducedComplete A
  obtain ⟨_,he,hspin,hcube⟩ := L.arc_admissible b z
  have hc := L.arc_code b z hz
  have hshell := Profile.channel_shell G hc he L.spectral.odd L.action hspin hcube V hv hg
  have hsep := L.arc_gram hμ hcf hL hr hu b z hz G hℓ
  have hvel := Arc.marked_fixed (H := ↥(scalarLevel hμ hcf))
    (C := G.pairTransfer.toLinearMap) hw m
  dsimp only at hvel ⊢
  rw [G.markedStep_eq] at hvel ⊢
  refine ⟨_,Profile.channel_leg G hc he (L.arc_matches b z) L.spectral.odd V K₂ K₃ hsep
    hex hshell _ h₂ ?_ h₃ ?_ hvel⟩
  · exact G.pair_joint L.action hc he L.spectral.odd hspin hcube hℓ
  · exact G.pair_joint L.action hc he L.spectral.odd hspin hcube hℓ

end UniqueCFT.Report.Radial.CubeChart
end

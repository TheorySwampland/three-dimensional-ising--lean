module

public import UniqueCFT.Model.Report.Null.PairStationary
public import UniqueCFT.Model.Report.Null.PairMirror
public import UniqueCFT.Model.Report.Spatial.ArcStationary

/-! Geometric symmetry of the actual stationary arc at every arity
and every finite coefficient order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Lift
open _root_.UniqueCFT.Radial (scalarLevel)
open _root_.UniqueCFT.Rigidity.Arc (inducedGroup inducedSpace)
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {V : Set LawProfile} {x : LawProfile}
    {C : Chart P n w a D.slot g V} (L : CubeChart D C x)
    {mesh : ℕ → ℝ} {R : ℝ}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh L.state.μ)
    (hcf : IsConformalField L.state.μ L.state.Δ)
    (hL : Local L.state.K R) (hr : R < 1/2)
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (b : Base A) (z : A ⊗[ℝ] L.germ.Base)
    (hz : coefficient b.residue.toLinearMap z = 0) (F : L.ArcFamily hμ hcf hL hr b z)
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A} (hℓ : L.ArcLaw b z ℓ)


open _root_.UniqueCFT.Radial (mirror)
open Rigidity.Profile (Config separation translate moveAll)

include hz hℓ

theorem arc_translate {y : Config ι} (hy : y ∈ (separation ι).region)
    (t : Rigidity.Profile.Vector) :
    Profile.markedKernel ι ℓ F.pairSection F.pairTransfer n (translate t y) =
      Profile.markedKernel ι ℓ F.pairSection F.pairTransfer n y := by
  obtain ⟨_,he,hspin,hcube⟩ := L.arc_admissible b z
  exact F.pair_translate L.action (L.arc_code b z hz) he L.spectral.odd hspin hcube hℓ hy t

theorem arc_permute {κ : Type} [Fintype κ] [DecidableEq κ] [Nontrivial κ]
    (ρ : κ ≃ ι) {y : Config ι} (hy : y ∈ (separation ι).region)
    (v : ι → A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    Profile.markedKernel κ ℓ F.pairSection F.pairTransfer n (Profile.permute ρ y) (v ∘ ρ) =
      Profile.markedKernel ι ℓ F.pairSection F.pairTransfer n y v := by
  obtain ⟨_,he,hspin,hcube⟩ := L.arc_admissible b z
  exact F.pair_permute L.action (L.arc_code b z hz) he L.spectral.odd hspin hcube hℓ ρ hy v

theorem arc_mirror (hu : L.state.PosteriorUnique)
    (g' : Generator) {y : Config ι} (hy : y ∈ (separation ι).region) :
    Profile.markedKernel ι ℓ F.pairSection F.pairTransfer n
      (moveAll (mirror (Profile.Frame.normal g')).motion y) =
      Profile.markedKernel ι ℓ F.pairSection F.pairTransfer n y := by
  obtain ⟨_,he,hspin,hcube⟩ := L.arc_admissible b z
  exact F.pair_mirror L.action (L.arc_code b z hz) he L.spectral.odd hspin hcube hℓ
    (L.arc_unique hu b z hz) g' hy

end UniqueCFT.Report.Radial.CubeChart
end

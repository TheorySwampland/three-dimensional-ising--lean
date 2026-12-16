module

public import UniqueCFT.Model.Report.Spatial.ArcBalance
public import UniqueCFT.Model.Report.Profile.ManyResidue
public import UniqueCFT.Model.Report.Spatial.ArcMany

/-! The residue of the smooth marked kernel is the actual real
primary correlation at every separated configuration. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Lift
open _root_.UniqueCFT.Radial (scalarLevel)
open _root_.UniqueCFT.Rigidity.Arc (RealJet)
open scoped Classical TensorProduct RealInnerProductSpace

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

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

theorem arc_kernel_residue (hu : L.state.PosteriorUnique)
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (b : Base A) (z : A ⊗[ℝ] L.germ.Base) (hz : coefficient b.residue.toLinearMap z = 0)
    (F : L.ArcFamily hμ hcf hL hr b z)
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A} (hℓ : L.ArcLaw b z ℓ)
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (y : Rigidity.Profile.Config ι) (hy : y ∈ (Rigidity.Profile.separation ι).region)
    (u : ι → A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    b.residue (Profile.markedKernel ι ℓ F.pairSection F.pairTransfer n y u) =
      _root_.UniqueCFT.Radial.primaryValue hμ hcf y
        (fun i => coefficient b.residue.toLinearMap (u i)) := by
  have hi := mean_residue L.state.sound L.state.eligible L.state.stationary hL
    (L.arc_code b z hz) (L.arc_matches b z) L.spectral.odd (L.arc_solved b z hz)
    (L.arc_unique hu b z hz) hℓ
  have hm := L.arc_many hμ hcf hL hr b z hz F hℓ y hy
  exact Profile.ManyLimit.residue hμ hcf L.state.fixed hL (b := b) (hb := C.ratio)
    (hC := F.pairTransfer_residue) (hJ := F.pair_residue) (hℓ := hi) hy hm u

end UniqueCFT.Report.Radial.CubeChart
end

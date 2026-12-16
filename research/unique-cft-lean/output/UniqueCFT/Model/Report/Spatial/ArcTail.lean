module

public import UniqueCFT.Model.Report.Null.PairTail
public import UniqueCFT.Model.Report.Spatial.ArcStationary

/-! The scalar Ward kernel of an actual stationary arc satisfies
the remote estimate needed for the once-regulated integral. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Lift
open _root_.UniqueCFT.Radial (scalarLevel level)
open _root_.UniqueCFT.Rigidity.Arc (RealJet TangentJet inducedGroup inducedSpace)
open _root_.UniqueCFT.Rigidity.Profile (Config separation)
open scoped Classical TensorProduct RealInnerProductSpace

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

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
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (b : Base A) (z : A ⊗[ℝ] L.germ.Base)
    (hz : coefficient b.residue.toLinearMap z = 0) (F : L.ArcFamily hμ hcf hL hr b z)
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A} (hℓ : L.ArcLaw b z ℓ)

include hz hℓ

theorem arc_tail :
    let _ := inducedGroup A
    let _ := inducedSpace A
    Rigidity.Ward.TailKernel (Profile.markedKernel (Option ι) ℓ F.pairSection F.pairTransfer n) := by
  obtain ⟨_,he,hspin,hcube⟩ := L.arc_admissible b z
  exact F.pair_tail (ι := ι) L.action (L.arc_code b z hz) he L.spectral.odd hspin hcube hℓ

end UniqueCFT.Report.Radial.CubeChart
end

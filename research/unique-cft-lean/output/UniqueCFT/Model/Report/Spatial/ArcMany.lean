module

public import UniqueCFT.Model.Report.Null.PairMany
public import UniqueCFT.Model.Report.Spatial.ArcStationary

/-! The physical center arc supplies all separated many-point limits
and their joint differentiability with precisely the level family
needed for the Ward induction. -/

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
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (b : Base A) (z : A ⊗[ℝ] L.germ.Base)
    (hz : coefficient b.residue.toLinearMap z = 0) (F : L.ArcFamily hμ hcf hL hr b z)
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A} (hℓ : L.ArcLaw b z ℓ)

include hz hℓ

theorem arc_many (x : Config ι) (hx : x ∈ (separation ι).region) :
    Profile.ManyLimit ℓ F.pairSection F.pairTransfer n x
      (Profile.markedKernel ι ℓ F.pairSection F.pairTransfer n x) := by
  obtain ⟨_,he,hspin,hcube⟩ := L.arc_admissible b z
  exact F.pair_many L.action (L.arc_code b z hz) he L.spectral.odd hspin hcube hℓ x hx

theorem arc_joint (x : Config ι) (hx : x ∈ (separation ι).region) :
    let _ := inducedGroup (A ⊗[ℝ] ↥(scalarLevel hμ hcf))
    let _ := inducedSpace (A ⊗[ℝ] ↥(scalarLevel hμ hcf))
    let _ := inducedGroup A
    let _ := inducedSpace A
    Rigidity.Ward.Joint (Profile.markedKernel ι ℓ F.pairSection F.pairTransfer n) x := by
  obtain ⟨_,he,hspin,hcube⟩ := L.arc_admissible b z
  exact F.pair_joint L.action (L.arc_code b z hz) he L.spectral.odd hspin hcube hℓ x hx

end UniqueCFT.Report.Radial.CubeChart
end

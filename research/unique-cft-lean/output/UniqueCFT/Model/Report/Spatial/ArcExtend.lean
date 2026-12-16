module

public import UniqueCFT.Model.Report.Spatial.ArcKernelProject
public import UniqueCFT.Lattice.Report.Profile.WardExtend

/-! Scalar extension of an actual Ward equation. The marked section
and its step are transported together, so there is no arbitrary
extension of the kernel on the complementary coefficient directions. -/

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
    {B : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]

theorem arc_extend (hu : L.state.PosteriorUnique)
    (b : Base A) (c : Base B) (d : Arc.Differential A B)
    (z : A ⊗[ℝ] L.germ.Base) (z' : B ⊗[ℝ] L.germ.Base)
    (hz : coefficient b.residue.toLinearMap z = 0)
    (he : d.project.toLinearMap.rTensor _ z = z')
    (F : L.ArcFamily hμ hcf hL hr b z)
    (G : L.ArcFamily hμ hcf hL hr c z')
    (hM : d.lowerMap (H := ↥(level hcf.1 3)) (E := ↥(Null.localized P.menu.A))
      (F.marker 3).M = (G.marker 3).M)
    (hC : d.lowerMap (H := ↥(level hcf.1 3)) (E := ↥(level hcf.1 3))
      (F.marker 3).C = (G.marker 3).C)
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A} {ℓ' : Arc.Local B P.menu.A →ₗ[B] B}
    (hℓ : L.ArcLaw b z ℓ) (hℓ' : L.ArcLaw c z' ℓ')
    {m : ℕ} (hw : Profile.WardFor (Real.log n) m F.scalarStep
      (Profile.markedKernel ι ℓ F.pairSection F.pairTransfer n)) :
    Profile.WardFor (Real.log n) m G.scalarStep
      (Profile.markedKernel ι ℓ' G.pairSection G.pairTransfer n) := by
  subst z'
  have hz' := L.projected_origin b c d.project z hz
  refine hw.extend (H := ↥(scalarLevel hμ hcf)) d
    (F.scalarStep_project d G hC.symm)
    (L.arc_kernel_project hμ hcf hL hr hu b c d z hz F G hM hC hℓ hℓ') ?_ ?_
  · let _ := inducedGroup (B ⊗[ℝ] ↥(scalarLevel hμ hcf))
    let _ := inducedSpace (B ⊗[ℝ] ↥(scalarLevel hμ hcf))
    let _ := inducedGroup B
    let _ := inducedSpace B
    exact fun x hx => (L.arc_joint hμ hcf hL hr c _ hz' G hℓ' x hx).toSlots
  · obtain ⟨_,hr',hs,hg⟩ := L.arc_admissible c (d.project.toLinearMap.rTensor _ z)
    exact G.pair_scalar L.action (L.arc_code c _ hz') hr' L.spectral.odd hs hg hℓ'

end UniqueCFT.Report.Radial.CubeChart
end

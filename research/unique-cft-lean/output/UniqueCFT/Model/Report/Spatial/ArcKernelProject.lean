module

public import UniqueCFT.Model.Report.Spatial.ArcMany
public import UniqueCFT.Model.Report.Spatial.ArcLower
public import UniqueCFT.Model.Report.Null.PairProjection

/-! The kernel of a marked family passes to the same kernel after
any change of coefficient algebra compatible with the two marking
operators. -/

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

theorem arc_kernel_project (hu : L.state.PosteriorUnique)
    (b : Base A) (c : Base B) (d : Arc.Differential A B) (z : A ⊗[ℝ] L.germ.Base)
    (hz : coefficient b.residue.toLinearMap z = 0)
    (F : L.ArcFamily hμ hcf hL hr b z)
    (G : L.ArcFamily hμ hcf hL hr c (d.project.toLinearMap.rTensor _ z))
    (hM : d.lowerMap (H := ↥(level hcf.1 3)) (E := ↥(Null.localized P.menu.A))
      (F.marker 3).M = (G.marker 3).M)
    (hC : d.lowerMap (H := ↥(level hcf.1 3)) (E := ↥(level hcf.1 3))
      (F.marker 3).C = (G.marker 3).C)
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A} {ℓ' : Arc.Local B P.menu.A →ₗ[B] B}
    (hℓ : L.ArcLaw b z ℓ) (hℓ' : L.ArcLaw c (d.project.toLinearMap.rTensor _ z) ℓ')
    (x : Config ι) (hx : x ∈ (separation ι).region) (v : ι → A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    d.project (Profile.markedKernel ι ℓ F.pairSection F.pairTransfer n x v) =
      Profile.markedKernel ι ℓ' G.pairSection G.pairTransfer n x
        (d.project.toLinearMap.rTensor _ ∘ v) := by
  have hz' := L.projected_origin b c d.project z hz
  exact (L.arc_many hμ hcf hL hr b z hz F hℓ x hx).map
    (L.arc_many hμ hcf hL hr c _ hz' G hℓ' x hx) d.project
    (d.project.toLinearMap.rTensor _) (L.arc_mean_project hu b c d.project z hz hℓ hℓ')
    (F.pairSection_project d G hM.symm) (F.pairTransfer_project d G hC.symm) v

end UniqueCFT.Report.Radial.CubeChart
end

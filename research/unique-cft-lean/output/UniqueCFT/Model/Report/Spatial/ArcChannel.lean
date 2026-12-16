module

public import UniqueCFT.Model.Report.Spatial.ArcFrame
public import UniqueCFT.Model.Report.Null.InnerLegs

/-! On a lower coefficient arc the actual tangent density has a
single symmetric leading channel. Its frame coordinates agree with
the projected physical marker. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Spatial Arc
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {V : Set LawProfile} {x : LawProfile}
    {C : Chart P n w a D.slot g V} (L : CubeChart D C x)
    {mesh : ℕ → ℝ} {R : ℝ}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh L.state.μ)
    (hcf : IsConformalField L.state.μ L.state.Δ)
    (hL : Lift.Local L.state.K R) (hr : R < 1/2)
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {B : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    (b : Base A) (c : Base B) (δ : Differential A B) (z : A ⊗[ℝ] L.germ.Base)
    (hz : coefficient b.residue.toLinearMap z = 0)
    (hf : taylorValue b z L.germ.drift = 0)
    (G : L.ArcFamily hμ hcf hL hr c (δ.project.toLinearMap.rTensor _ z))
    {ℓ : Local B P.menu.A →ₗ[B] B}
    (hℓ : L.ArcLaw c (δ.project.toLinearMap.rTensor _ z) ℓ)
    {W : Local B P.menu.A}
    (hW : Ratio w a W (δ.dot.rTensor _ (L.arcInput b z)))
    (hflip : W = (tableSpin P.menu.flip).baseChange B W)
    (hG : ∀ d, W = (Cube.action.reading L.action.act d).baseChange B W)
    (hzero : ℓ W = 0)

include hz hflip hG in
omit [FiniteDimensional ℝ A] in
theorem arc_scalar_frame :
    Profile.Frame.output G 3 W =
      scalarFrame hμ hcf B (levelProject hμ hcf B 3 ((G.marker 3).L W)) := by
  apply (Profile.Frame.coord B hμ hcf 3).injective
  rw [Profile.Frame.output_apply,LinearEquiv.apply_symm_apply,scalarFrame_coord,
    L.arc_density_included hμ hcf hL hr b c δ z hz G hflip hG]

end UniqueCFT.Report.Radial.CubeChart
end

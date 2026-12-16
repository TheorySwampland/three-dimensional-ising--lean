module

public import UniqueCFT.Model.Report.Spatial.ArcInvisible
public import UniqueCFT.Model.Report.Spatial.ArcDensity

/-! The tangent density on the projected stationary arc has no
energy below three. Its degree-three reading is fixed by the
posterior including the exact volume factor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Spatial Arc
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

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
    {A B : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    (b : Base A) (c : Base B) (δ : Differential A B) (z : A ⊗[ℝ] L.germ.Base)
    (hz : coefficient b.residue.toLinearMap z = 0)
    (hf : taylorValue b z L.germ.drift = 0)
    (F : L.ArcFamily hμ hcf hL hr c (δ.project.toLinearMap.rTensor _ z))
    {V : Local B P.menu.A} {ℓ : Local B P.menu.A →ₗ[B] B}
    (hV : Ratio w a V (δ.dot.rTensor _ (L.arcInput b z)))
    (hflip : V = (tableSpin P.menu.flip).baseChange B V)

include hz hf hV hflip

theorem arc_density_lower
    (hG : ∀ d, V = (Cube.action.reading L.action.act d).baseChange B V)
    (hℓ : L.ArcLaw c (δ.project.toLinearMap.rTensor _ z) ℓ) (hzero : ℓ V = 0)
    (d : ℝ) (hd : d < 3) :
    (F.marker d).L V = 0 :=
  L.arc_lower_of_transport b c δ z hz hf hμ hcf hL hr F hV
    (L.arc_transport b c δ z hz hf hV hflip) hflip hG hℓ hzero d hd

theorem arc_density_three :
    levelProject hμ hcf B 3 ((F.marker 3).L V) =
      (n:B)^3 • levelProject hμ hcf B 3 ((F.marker 3).C ((F.marker 3).L V)) :=
  L.arc_three_of_transport b c δ z hz hf hμ hcf hL hr F hV
    (L.arc_transport b c δ z hz hf hV hflip)

end UniqueCFT.Report.Radial.CubeChart
end

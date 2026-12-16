module

public import UniqueCFT.Model.Report.Spatial.ArcBelow
public import UniqueCFT.Model.Report.Null.VacuumEnergy

/-! The scalar density of a stationary coefficient arc has a
summable response against every rapid reading. Its spatial decay is
uniformly bounded by a gauge before any far cutoff is chosen. -/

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

    (hG : ∀ d, V = (Cube.action.reading L.action.act d).baseChange B V)
    (hℓ : L.ArcLaw c (δ.project.toLinearMap.rTensor _ z) ℓ) (hzero : ℓ V = 0)

include hz hf F hV hflip hG hℓ hzero

theorem arc_fourth : Far.Fourth ℓ V := by
  let z₀ := δ.project.toLinearMap.rTensor _ z
  have hz₀ := L.projected_origin b c δ.project z hz
  obtain ⟨_,hc,hspin,_⟩ := L.arc_admissible c z₀
  exact F.fourth_energy (L.arc_code c z₀ hz₀) hc L.spectral.odd hspin hℓ
    (L.scalar_of_cube hflip hG hzero)
    (L.arc_density_lower hμ hcf hL hr b c δ z hz hf F hV hflip hG hℓ hzero)

theorem arc_susceptible : Susceptible ℓ V :=
  (L.arc_fourth hμ hcf hL hr b c δ z hz hf F hV hflip hG hℓ hzero).susceptible
    (StationaryLaw.meanContinuous hℓ)

end UniqueCFT.Report.Radial.CubeChart
end

module

public import UniqueCFT.Model.Report.Spatial.ArcResponse
public import UniqueCFT.Model.Report.Spatial.ArcVacuum
public import UniqueCFT.Model.Report.Null.MeanSpatial

/-! The actual response identity along a stationary physical arc.
Summability and the vacuum boundary estimates are supplied by its
own lower-order radial family. -/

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
    (hu : L.state.PosteriorUnique)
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
    (F : L.ArcFamily hμ hcf hL hr c (δ.project.toLinearMap.rTensor _ z))
    {Λ : Local A P.menu.A →ₗ[A] A} {ℓ : Local B P.menu.A →ₗ[B] B}
    (hℓ : L.ArcLaw c (δ.project.toLinearMap.rTensor _ z) ℓ)
    (hΛ : L.ArcLaw b z Λ)
    {W : Local B P.menu.A}
    (hW : Ratio w a W (δ.dot.rTensor _ (L.arcInput b z)))
    (hflip : W = (tableSpin P.menu.flip).baseChange B W)
    (hG : ∀ d, W = (Cube.action.reading L.action.act d).baseChange B W)
    (hzero : ℓ W = 0)

omit [FiniteDimensional ℝ A] in
include hz F hℓ in
theorem arc_mean_spatial (J : Local B P.menu.A) :
    SpatialBound n (meanToMark ℓ) J ℓ P.menu.flip (L.action.act Cube.negative) := by
  let u := δ.project.toLinearMap.rTensor _ z
  obtain ⟨_,he,hspin,hcube⟩ := L.arc_admissible c u
  exact F.spatialMean (L.arc_code c u (L.projected_origin b c δ.project z hz))
    he L.spectral.odd L.action hspin (hcube Cube.negative) hℓ J

include hu hz hf F hℓ hΛ hW hflip hG hzero in
theorem arc_expectation (J : Local A P.menu.A) (l : B →ₗ[ℝ] ℝ) :
    l (δ.dot (Λ J)) = l (ℓ (δ.dot.rTensor _ J)) +
      ∑' i, l (ℓ (prod B P.menu.A (δ.project.toLinearMap.rTensor _ J)
        (shiftA B P.menu.A i W))) :=
  L.arc_response hu b c δ z hz hf hℓ hΛ hW hflip hG hzero
    (L.arc_susceptible hμ hcf hL hr b c δ z hz hf F hW hflip hG hℓ hzero)
    (L.arc_mean_spatial hμ hcf hL hr b c δ z hz F hℓ) J l

include hu hz hf F hℓ hΛ in
theorem arc_density_response :
    ∃ W : Local B P.menu.A,
      Ratio w a W (δ.dot.rTensor _ (L.arcInput b z)) ∧
      ScalarDensity ℓ P.menu.flip (L.action.act Cube.negative) W ∧
      (∀ d, W = (Cube.action.reading L.action.act d).baseChange B W) ∧ Susceptible ℓ W ∧
      ∀ (J : Local A P.menu.A) (l : B →ₗ[ℝ] ℝ),
        l (δ.dot (Λ J)) = l (ℓ (δ.dot.rTensor _ J)) +
          ∑' i, l (ℓ (prod B P.menu.A (δ.project.toLinearMap.rTensor _ J)
            (shiftA B P.menu.A i W))) := by
  obtain ⟨U,hU,hp,hg,h₀⟩ := L.arc_scalar b c δ z hz hf hℓ
  exact ⟨U,hU,L.scalar_of_cube hp hg h₀,hg,
    L.arc_susceptible hμ hcf hL hr b c δ z hz hf F hU hp hg hℓ h₀,
    L.arc_expectation hu hμ hcf hL hr b c δ z hz hf F hℓ hΛ hU hp hg h₀⟩

end UniqueCFT.Report.Radial.CubeChart
end

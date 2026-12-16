module

public import UniqueCFT.Model.Report.Spatial.ArcExpectation
public import UniqueCFT.Lattice.Report.Arc.Far.GridResponse

/-! Physical finite products at independent lattice and inner-ball scales. -/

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

open Arc.Far
open Rigidity.Profile (Grid placeGrid radialCut site)

variable {H : Type} [AddCommGroup H] [Module ℝ H] {ι : Type*} [Fintype ι]

include hu hz hf F hℓ hΛ hW hflip hG hzero in
theorem arc_grid_response (k r : ℕ) (l : B →ₗ[ℝ] ℝ)
    (M : ι → Mark A H →ₗ[A] Local A P.menu.A) (u : ι → Mark A H)
    (y : Grid (ι × Fin 3)) :
    let X := legs (fun i => δ.lowerMap (M i)) (fun i => δ.project.toLinearMap.rTensor _ (u i))
      (placeGrid y)
    l (δ.dot (Λ (bundle (legs M u (placeGrid y))))) =
      (∑ i, l (ℓ (prod B P.menu.A (shiftA B P.menu.A (placeGrid y i)
        (Far.interior δ (M i) (u i) W (taper C.ratio r 0))) (omitAt X i)))) +
      ∑' t : Site, Rigidity.Profile.exterior radialCut (site n k y)
        ((n:ℝ)^r / (n:ℝ)^k) (site n k t) *
          l (ℓ (prod B P.menu.A (bundle X) (shiftA B P.menu.A t W))) :=
  Far.grid_response C.ratio k r δ Λ
    (L.arc_susceptible hμ hcf hL hr b c δ z hz hf F hW hflip hG hℓ hzero)
    l M u y (L.arc_expectation hu hμ hcf hL hr b c δ z hz hf F hℓ hΛ hW hflip hG hzero _ l)

include hz hf F hℓ hW hflip hG hzero in
theorem arc_grid_summable (k r : ℕ) (l : B →ₗ[ℝ] ℝ) (X : ι → Local B P.menu.A)
    (y : Grid (ι × Fin 3)) :
    Summable (fun t => Rigidity.Profile.exterior radialCut (site n k y)
      ((n:ℝ)^r / (n:ℝ)^k) (site n k t) *
        l (ℓ (prod B P.menu.A (bundle X) (shiftA B P.menu.A t W)))) :=
  Far.grid_summable C.ratio k r
    (L.arc_susceptible hμ hcf hL hr b c δ z hz hf F hW hflip hG hℓ hzero) l X y

end UniqueCFT.Report.Radial.CubeChart
end

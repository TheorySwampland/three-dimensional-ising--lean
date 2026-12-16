module

public import UniqueCFT.Lattice.Report.Arc.Far.BundleResponse
public import UniqueCFT.Lattice.Report.Arc.Far.ExteriorGrid

/-! The scale and the inner cutoff radius are independent powers of
the lattice dilation. Thus this split applies to all stencil offsets,
including the rounded power used in the inner-ball estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type} {ι : Type*}

namespace Far

open Rigidity.Profile (Grid placeGrid radialCut site)

variable {H : Type} [AddCommGroup H] [Module ℝ H] [Fintype ι]
    [FiniteDimensional ℝ B] {V : Local B Y} {ℓ : Local B Y →ₗ[B] B} {b : ℕ}

theorem grid_response (hb : 2 ≤ b) (n r : ℕ) (D : Differential A B)
    (L : Local A Y →ₗ[A] A) (h : Susceptible ℓ V) (l : B →ₗ[ℝ] ℝ)
    (M : ι → Mark A H →ₗ[A] Local A Y) (u : ι → Mark A H)
    (y : Grid (ι × Fin 3))
    (he : let F := bundle (legs M u (placeGrid y))
      l (D.dot (L F)) = l (ℓ (D.dot.rTensor _ F)) +
        ∑' z : Site, l (ℓ (prod B Y (D.project.toLinearMap.rTensor _ F) (shiftA B Y z V)))) :
    let F := legs (fun i => D.lowerMap (M i)) (fun i => D.project.toLinearMap.rTensor _ (u i))
      (placeGrid y)
    l (D.dot (L (bundle (legs M u (placeGrid y))))) =
      (∑ i, l (ℓ (prod B Y (shiftA B Y (placeGrid y i)
        (interior D (M i) (u i) V (taper hb r 0))) (omitAt F i)))) +
      ∑' z : Site, Rigidity.Profile.exterior radialCut (site b n y)
        ((b:ℝ)^r / (b:ℝ)^n) (site b n z) * l (ℓ (prod B Y (bundle F) (shiftA B Y z V))) := by
  simpa only [exterior_grid hb n r] using
    bundle_response D L h l M u (placeGrid y) (taper hb r 0) he

omit [FiniteDimensional ℝ B] in
theorem grid_summable (hb : 2 ≤ b) (n r : ℕ) (h : Susceptible ℓ V)
    (l : B →ₗ[ℝ] ℝ) (F : ι → Local B Y) (y : Grid (ι × Fin 3)) :
    Summable (fun z => Rigidity.Profile.exterior radialCut (site b n y)
      ((b:ℝ)^r / (b:ℝ)^n) (site b n z) * l (ℓ (prod B Y (bundle F) (shiftA B Y z V)))) := by
  simpa only [exterior_grid hb n r] using bundle_outside h l F (taper hb r 0) (placeGrid y)

end Far

end UniqueCFT.Report.Arc
end

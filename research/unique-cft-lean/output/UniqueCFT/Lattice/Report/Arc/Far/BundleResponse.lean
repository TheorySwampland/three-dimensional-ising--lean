module

public import UniqueCFT.Lattice.Report.Arc.Far.Interior
public import UniqueCFT.Lattice.Report.Arc.Susceptibility

/-! Exact decomposition of the differentiated multipoint reading.
A shifted interior response is paired with all the other slots. The
remaining absolutely convergent series carries the exterior weight. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type} {ι : Type*}

namespace Far

variable {H : Type} [AddCommGroup H] [Module ℝ H] [Fintype ι]
    [FiniteDimensional ℝ B] {V : Local B Y} {ℓ : Local B Y →ₗ[B] B}

theorem bundle_response (D : Differential A B) (L : Local A Y →ₗ[A] A)
    (h : Susceptible ℓ V) (l : B →ₗ[ℝ] ℝ)
    (M : ι → Mark A H →ₗ[A] Local A Y) (u : ι → Mark A H) (y : ι → Site)
    (χ : Site →₀ ℝ)
    (he : let F := bundle (legs M u y)
      l (D.dot (L F)) = l (ℓ (D.dot.rTensor _ F)) +
        ∑' z : Site, l (ℓ (prod B Y (D.project.toLinearMap.rTensor _ F) (shiftA B Y z V)))) :
    let F := legs (fun i => D.lowerMap (M i)) (fun i => D.project.toLinearMap.rTensor _ (u i)) y
    l (D.dot (L (bundle (legs M u y)))) =
      (∑ i, l (ℓ (prod B Y (shiftA B Y (y i) (interior D (M i) (u i) V χ)) (omitAt F i)))) +
      ∑' z : Site, exterior χ y z * l (ℓ (prod B Y (bundle F) (shiftA B Y z V))) := by
  intro F
  dsimp only at he
  rw [project_bundle,lower_legs] at he
  rw [he,exterior_split χ y (h.summable l (bundle F)),←add_assoc]
  have hw := interior_bundle D M u y V χ
  dsimp only at hw
  rw [lower_legs] at hw
  have hp := congrArg (fun v => l (ℓ v)) hw
  simp only [map_add,map_sum,weigh_linear ℓ,weigh_map l] at hp
  exact congrArg (· + _) hp

omit [FiniteDimensional ℝ B] in
theorem bundle_outside (h : Susceptible ℓ V) (l : B →ₗ[ℝ] ℝ)
    (F : ι → Local B Y) (χ : Site →₀ ℝ) (y : ι → Site) :
    Summable (fun z => exterior χ y z * l (ℓ (prod B Y (bundle F) (shiftA B Y z V)))) :=
  (exterior_weight χ y (h.summable l (bundle F))).summable

end Far

end UniqueCFT.Report.Arc
end

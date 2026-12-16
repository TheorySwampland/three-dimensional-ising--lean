module

public import UniqueCFT.Lattice.Report.Arc.Far.BundleDerivative
public import UniqueCFT.Lattice.Report.Arc.Far.ExteriorWeight
import Mathlib.Tactic.Abel

/-! At a marked site, combine the ordinary variation of the marker
with the density insertions inside its translated window. This
identity also retains the variation of the full input vector. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type} {ι : Type*}

namespace Far

variable {H : Type} [AddCommGroup H] [Module ℝ H]

def interior (D : Differential A B) (M : Mark A H →ₗ[A] Local A Y)
    (u : Mark A H) (V : Local B Y) (χ : Site →₀ ℝ) : Local B Y :=
  covariant D M V χ (D.project.toLinearMap.rTensor _ u) + D.lowerMap M (D.dot.rTensor _ u)

theorem interior_apply (D : Differential A B) (M : Mark A H →ₗ[A] Local A Y)
    (u : Mark A H) (V : Local B Y) (χ : Site →₀ ℝ) :
    interior D M u V χ =
      D.dot.rTensor _ (M u) + prod B Y (D.project.toLinearMap.rTensor _ (M u)) (insertions V χ) := by
  rw [interior,covariant_apply,D.dot_apply,D.lower_apply]
  abel

def legs (M : ι → Mark A H →ₗ[A] Local A Y) (u : ι → Mark A H)
    (y : ι → Site) (i : ι) : Local A Y := shiftA A Y (y i) (M i (u i))

variable [FiniteDimensional ℝ B]

theorem lower_legs (D : Differential A B) (M : ι → Mark A H →ₗ[A] Local A Y)
    (u : ι → Mark A H) (y : ι → Site) :
    (fun i => D.project.toLinearMap.rTensor _ (legs M u y i)) =
      legs (fun i => D.lowerMap (M i)) (fun i => D.project.toLinearMap.rTensor _ (u i)) y := by
  funext i
  rw [legs,legs,tensor_shift,D.lower_apply]

variable [Fintype ι]

theorem slot_window (F : ι → Local B Y) (i : ι) (t : Site) (V : Local B Y) (χ : Site →₀ ℝ) :
    prod B Y (prod B Y (F i) (shiftA B Y t (insertions V χ))) (omitAt F i) =
      weigh χ (fun z => prod B Y (bundle F) (shiftA B Y (t+z) V)) := by
  have he :
      prod B Y (prod B Y (F i) (shiftA B Y t (insertions V χ))) (omitAt F i) =
      prod B Y (prod B Y (F i) (omitAt F i)) (shiftA B Y t (insertions V χ)) := by
    exact eval_ext fun x => by simp only [eval_prod,mul_right_comm]
  rw [he,bundle_slot,insertions,weigh_linear,weigh_linear]
  simp only [shift_shift]

theorem interior_bundle (D : Differential A B) (M : ι → Mark A H →ₗ[A] Local A Y)
    (u : ι → Mark A H) (y : ι → Site) (V : Local B Y) (χ : Site →₀ ℝ) :
    let F := fun i => D.project.toLinearMap.rTensor _ (legs M u y i)
    D.dot.rTensor _ (bundle (legs M u y)) +
      ∑ i, weigh χ (fun z => prod B Y (bundle F) (shiftA B Y (y i+z) V)) =
    ∑ i, prod B Y (shiftA B Y (y i) (interior D (M i) (u i) V χ)) (omitAt F i) := by
  intro F
  rw [dot_bundle,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : shiftA B Y (y i) (D.project.toLinearMap.rTensor _ (M i (u i))) = F i :=
    (tensor_shift _ _ _).symm
  rw [interior_apply,map_add,shift_prod,he,map_add,LinearMap.add_apply,slot_window]
  exact congrArg (fun x => prod B Y x (omitAt F i) + _) (tensor_shift D.dot _ _)

end Far

end UniqueCFT.Report.Arc
end

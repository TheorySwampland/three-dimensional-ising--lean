module

public import UniqueCFT.Entropy.StatePin
public import UniqueCFT.Entropy.StateTrace
public import UniqueCFT.Entropy.MatrixOverlap

/-!
# Compatible positive families on local spin algebras

We work over the complex numbers even though the square-root state has
real entries. The order interval below this state tests extremality against
all compatible positive summands, with no normalization imposed on a summand.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open MeasureTheory Matrix
open scoped ComplexOrder

/-- A positive linear functional on finite subsystems, compatible under inclusion. -/
structure PositiveNet (ι : Type*) [DecidableEq ι] where
  density : ∀ s : Finset ι, Matrix (Pattern s) (Pattern s) ℂ
  positive : ∀ s, (density s).PosSemidef
  marginal : ∀ {s t u} (hd : Disjoint s t) (hu : s ∪ t = u) (x y : Pattern s),
    density s x y = ∑ z : Pattern t,
      density u ((split hd hu).symm (x, z)) ((split hd hu).symm (y, z))

variable {ι : Type*} [DecidableEq ι] {s t u : Finset ι}

namespace PositiveNet

variable (F : PositiveNet ι)

def diag (x : Pattern s) : ℝ := (F.density s x x).re

theorem diag_nonneg (x : Pattern s) : 0 ≤ F.diag x :=
  (Complex.nonneg_iff.mp ((F.positive s).diag_nonneg (i := x))).1

theorem norm_le (x y : Pattern s) :
    ‖F.density s x y‖ ≤ Real.sqrt (F.diag x) * Real.sqrt (F.diag y) :=
  norm_entry_le (F.positive s) x y

theorem diag_marginal (hd : Disjoint s t) (hu : s ∪ t = u) (x : Pattern s) :
    F.diag x = ∑ z : Pattern t, F.diag ((split hd hu).symm (x,z)) := by
  unfold diag
  rw [F.marginal hd hu, Complex.re_sum]

theorem diag_marginal_left (hd : Disjoint s t) (hu : s ∪ t = u) (z : Pattern t) :
    F.diag z = ∑ x : Pattern s, F.diag ((split hd hu).symm (x,z)) := by
  rw [F.diag_marginal hd.symm ((Finset.union_comm _ _).trans hu)]
  simp only [split_symm_swap hd hu]

def mass : ℝ := F.diag (s := ∅) (fun _ => false)

theorem mass_nonneg : 0 ≤ F.mass := F.diag_nonneg _

theorem sum_diag (s : Finset ι) : ∑ x : Pattern s, F.diag x = F.mass := by
  let e := split (show Disjoint (∅ : Finset ι) s by simp) (Finset.empty_union s)
  rw [mass, F.diag_marginal (show Disjoint (∅ : Finset ι) s by simp) (Finset.empty_union s)]
  refine Finset.sum_congr rfl fun x _ => congrArg F.diag ?_
  apply e.injective
  rw [Equiv.apply_symm_apply]
  exact Prod.ext (Subsingleton.elim _ _) rfl

end PositiveNet

/-- The compatible infinite-volume square-root state on the local algebras. -/
def squareRootNet (ν : ProbabilityMeasure (ι → Bool)) : PositiveNet ι where
  density s := (localState ν s).map Complex.ofReal
  positive s := complexLift_posSemidef (localState_posSemidef ν s)
  marginal hd hu x y := by
    simp only [Matrix.map_apply]
    rw [localState_marginal ν hd hu, Complex.ofReal_sum]

@[simp] theorem squareRootNet_diag (ν : ProbabilityMeasure (ι → Bool)) (x : Pattern s) :
    (squareRootNet ν).diag x = weight ν x := by
  simp [PositiveNet.diag, squareRootNet, localState_diag, weight]

@[simp] theorem squareRootNet_mass (ν : ProbabilityMeasure (ι → Bool)) :
    (squareRootNet ν).mass = 1 := by
  simp [PositiveNet.mass]

/-- An additive splitting into two compatible positive functionals. -/
def Decomposition (ν : ProbabilityMeasure (ι → Bool)) (F G : PositiveNet ι) : Prop :=
  ∀ s (x y : Pattern s), F.density s x y + G.density s x y = (localState ν s x y : ℂ)

/-- Purity tested by all positive splittings of the full local state family. -/
def PureState (ν : ProbabilityMeasure (ι → Bool)) : Prop :=
  ∀ F G : PositiveNet ι, Decomposition ν F G →
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ ∀ s (x y : Pattern s),
      F.density s x y = ((c * localState ν s x y : ℝ) : ℂ)

namespace Decomposition

variable {ν : ProbabilityMeasure (ι → Bool)} {F G : PositiveNet ι} (h : Decomposition ν F G)
include h

theorem swap : Decomposition ν G F := fun s x y => (add_comm _ _).trans (h s x y)

theorem re_add (x y : Pattern s) :
    (F.density s x y).re + (G.density s x y).re = localState ν s x y :=
  congrArg Complex.re (h s x y)

theorem diag_add (x : Pattern s) : F.diag x + G.diag x = weight ν x :=
  (h.re_add x x).trans (localState_diag ν x)

theorem diag_le (x : Pattern s) : F.diag x ≤ weight ν x :=
  (le_add_of_nonneg_right (G.diag_nonneg x)).trans_eq (h.diag_add x)

theorem mass_add : F.mass + G.mass = 1 :=
  (h.diag_add (s := ∅) (fun _ => false)).trans (weight_empty ν _)

theorem mass_le : F.mass ≤ 1 := (le_add_of_nonneg_right G.mass_nonneg).trans_eq h.mass_add

theorem entry_le (x y : Pattern s) : localState ν s x y ≤
    Real.sqrt (F.diag x) * Real.sqrt (F.diag y) +
    Real.sqrt (weight ν x - F.diag x) * Real.sqrt (weight ν y - F.diag y) := by
  rw [← h.re_add, ← h.diag_add x, ← h.diag_add y, add_sub_cancel_left, add_sub_cancel_left]
  exact add_le_add ((Complex.re_le_norm _).trans (F.norm_le x y))
    ((Complex.re_le_norm _).trans (G.norm_le x y))

end Decomposition
end UniqueCFT.Entropy
end

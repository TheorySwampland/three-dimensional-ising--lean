module

public import UniqueCFT.Entropy.Isolated.LatticeDelete
public import UniqueCFT.Lattice.ContactTransfer.Pair
public import UniqueCFT.Entropy.SweepExterior
import Mathlib.Tactic.Linarith

/-!
# Truncating the lattice exterior at a finite observation radius

The exterior of a finite set is represented by a sum of three finite
entropies. Its excess over a truncated exterior is bounded by the
information between the entire enclosed set and the discarded tail.
Only the entropy triangle and exterior monotonicity are needed here.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Isolated

open Entropy Entropy.Sweep QFTModel.Ising3D

variable {X A B C T : Finset PlaneSite} (ν : CriticalState)

/-- Entropy difference at a single frame, before averaging. -/
def deletion (ν : CriticalState) (A B X : Finset PlaneSite) : ℝ :=
  (planeEntropy ν A - planeEntropy ν (A \ X)) -
    (planeEntropy ν B - planeEntropy ν (B \ X))

theorem deletion_nonneg (hx : X ⊆ A) (hab : A ⊆ B) : 0 ≤ deletion ν A B X := by
  have hi : A ∩ (B \ X) = A \ X := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hab h.1,h.2⟩⟩
  have hu : A ∪ (B \ X) = B := by
    refine Finset.Subset.antisymm (Finset.union_subset hab Finset.sdiff_subset) ?_
    intro i hi
    exact Finset.mem_union.mpr (or_iff_not_imp_left.mpr fun h =>
      Finset.mem_sdiff.mpr ⟨hi,fun he => h (hx he)⟩)
  have h := planeEntropy_submodular ν A (B \ X)
  rw [hi,hu] at h
  unfold deletion
  linarith only [h]

theorem truncate_exterior (hx : X ⊆ B) (hb : B ⊆ T) :
    planeEntropy ν X + planeEntropy ν B - planeEntropy ν (B \ X) ≤
      cmi (planeEntropy ν) X ∅ (T \ B) +
        (planeEntropy ν B + planeEntropy ν T - planeEntropy ν (T \ B)) := by
  have hu : (X ∪ (T \ B)) ∪ (B \ X) = T := by
    rw [Finset.union_right_comm,Finset.union_sdiff_of_subset hx,Finset.union_sdiff_of_subset hb]
  have hd : Disjoint (X ∪ (T \ B)) (B \ X) :=
    Finset.disjoint_union_left.mpr ⟨disjoint_sdiff_self_right,
      disjoint_sdiff_self_left.mono_right Finset.sdiff_subset⟩
  have hm : |planeEntropy ν T - planeEntropy ν (X ∪ (T \ B))| ≤ planeEntropy ν (B \ X) :=
    regionEntropy_abs_sub (planeLaw ν) hd hu
  simp only [cmi,Finset.union_empty,Finset.empty_union,planeEntropy_empty,sub_zero]
  linarith only [(abs_le.mp hm).1]

theorem compare_deletion (hx : X ⊆ A) (hab : A ⊆ B) (hd : Disjoint C A) (hb : B ⊆ T) :
    cmi (planeEntropy ν) X ∅ C - cmi (planeEntropy ν) X ∅ (T \ B) -
      (planeEntropy ν B + planeEntropy ν T - planeEntropy ν (T \ B)) ≤ deletion ν A B X := by
  have h : cmi (planeEntropy ν) X ∅ C ≤
      planeEntropy ν X + planeEntropy ν A - planeEntropy ν (A \ X) := by
    simp only [cmi,Finset.union_empty,Finset.empty_union,planeEntropy_empty,sub_zero]
    exact regionEntropy_exteriorMonotone (planeLaw ν) X C X A Finset.Subset.rfl hx hd
  unfold deletion
  linarith only [h,truncate_exterior ν (hx.trans hab) hb]

end UniqueCFT.Isolated
end

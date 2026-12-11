module

public import NonGaussianQFT.Fold.Law
public import NonGaussianQFT.Current.Ratio

/-! Removing a set and its mirror from the exterior partition function. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

open Classical
open scoped BigOperators

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

namespace FoldedGraph

variable (M : FoldedGraph V E)

variable {U T : Finset V}

theorem front_sdiff (hu : U ⊆ M.side) :
    M.front \ U = (M.side \ U) ∪ M.plane := by
  ext x
  have hp : x ∈ U → x ∉ M.plane := fun h => Finset.disjoint_left.mp M.disjoint (hu h)
  simp only [front, Finset.mem_sdiff, Finset.mem_union]
  tauto

theorem both_sdiff (hu : U ⊆ M.side) (ht : T ⊆ M.side) :
    M.both (M.side \ U) T = M.both M.side T \ U := by
  ext x
  have hp : x ∈ U → x ∉ M.plane := fun h => Finset.disjoint_left.mp M.disjoint (hu h)
  have hn : x ∈ U → M.flip x ∉ T := fun h he => M.opposite x (hu h) (ht he)
  simp only [mem_both, Finset.mem_sdiff]
  tauto

theorem both_sdiff_left (hu : U ⊆ M.side) :
    M.both (M.side \ U) M.side = Finset.univ \ U := by
  rw [M.both_sdiff hu (Finset.Subset.refl _), M.both_side]

theorem side_subset_both (T : Finset V) : M.side ⊆ M.both M.side T :=
  fun _ h => M.mem_both.mpr (.inl (.inl h))

theorem both_subset_sdiff (hu : U ⊆ M.side) :
    M.both (M.side \ U) (M.side \ U) ⊆ Finset.univ \ U := by
  rw [M.both_sdiff hu Finset.sdiff_subset]
  exact Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _)

theorem both_swap {S : Finset V} (hs : S ⊆ M.side) (ht : T ⊆ M.side) :
    M.full.Z (M.both S T) 0 = M.full.Z (M.both T S) 0 := by
  rw [M.join_zero hs ht, M.join_zero ht hs]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The folded exterior factor, expressed in the graph with both copies of U removed. -/
def exterior (U : Finset V) : ℝ :=
  M.full.Z (M.both (M.side \ U) (M.side \ U)) 0 / M.vacuum

theorem exterior_nonneg (U : Finset V) : 0 ≤ M.exterior U :=
  div_nonneg (M.full.Z_pos _).le M.vacuum_pos.le

theorem exterior_eq (hu : U ⊆ M.side) :
    M.exterior U =
      (M.full.Z (M.both M.side (M.side \ U) \ U) 0 / M.full.Z (M.both M.side (M.side \ U)) 0) *
        (M.full.Z (Finset.univ \ U) 0 / M.vacuum) := by
  unfold exterior
  rw [M.both_sdiff hu Finset.sdiff_subset, ← M.both_sdiff_left hu,
    M.both_swap Finset.sdiff_subset (Finset.Subset.refl _)]
  have h := M.full.Z_pos (M.both M.side (M.side \ U))
  field_simp

theorem exterior_lower (hu : U ⊆ M.side) :
    (M.full.Z (Finset.univ \ U) 0 / M.vacuum)^2 ≤ M.exterior U := by
  rw [M.exterior_eq hu, sq]
  exact mul_le_mul_of_nonneg_right
    (M.full.Z_sdiff_ratio_antitone (hu.trans (M.side_subset_both _)) (Finset.subset_univ _))
    (div_nonneg (M.full.Z_pos _).le M.vacuum_pos.le)

theorem exterior_upper (hu : U ⊆ M.side) :
    M.exterior U ≤ (M.full.Z (M.side \ U) 0 / M.full.Z M.side 0) *
      (M.full.Z (Finset.univ \ U) 0 / M.vacuum) := by
  rw [M.exterior_eq hu]
  exact mul_le_mul_of_nonneg_right
    (M.full.Z_sdiff_ratio_antitone hu (M.side_subset_both _))
    (div_nonneg (M.full.Z_pos _).le M.vacuum_pos.le)

end FoldedGraph
end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
end

module

public import UniqueCFT.Lattice.Planar.Patch
public import UniqueCFT.Lattice.Narrow.Union

/-! The inner record and the reference window may have many connected
components. In particular, a separated family can be updated as one
patch when comparing its exterior σ-algebra with the individual ones. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Patch

open Set Narrow

def union (i j : Patch) : Patch where
  core := i.core ∪ j.core
  window := i.window ∪ j.window
  nonempty := i.nonempty.mono subset_union_left
  open_core := i.open_core.union j.open_core
  open_window := i.open_window.union j.open_window
  bounded := i.bounded.union j.bounded
  buffer := by rw [closure_union]; exact union_subset_union i.buffer j.buffer
  core_cover := (i.core_cover.union j.core_cover).mono
    ((frontier_union_subset _ _).trans (union_subset_union inter_subset_left inter_subset_right))
  window_cover := (i.window_cover.union j.window_cover).mono
    ((frontier_union_subset _ _).trans (union_subset_union inter_subset_left inter_subset_right))

theorem exists_union (i j : Patch) : ∃ k : Patch, k.core = i.core ∪ j.core :=
  ⟨i.union j, rfl⟩

theorem exists_biUnion (A : Finset Patch) (hA : A.Nonempty) :
    ∃ j : Patch, j.core = ⋃ i ∈ A, i.core := by
  classical
  induction A using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hA).elim
  | @insert i A _ ih =>
    rcases A.eq_empty_or_nonempty with rfl | h
    · exact ⟨i, by simp⟩
    obtain ⟨j, hj⟩ := ih h
    refine ⟨i.union j, ?_⟩
    change i.core ∪ j.core = _
    simp [hj]

end UniqueCFT.Entropy.Planar.Patch
end

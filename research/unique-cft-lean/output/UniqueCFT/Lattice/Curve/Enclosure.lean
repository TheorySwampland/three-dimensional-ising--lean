module

public import UniqueCFT.Lattice.Planar.Cover
import Mathlib.Topology.Connected.Clopen

/-! A reference patch for a measured window can be chosen with
the full system in its core and the classical part outside the core.
An empty full system uses a spare core in the surrounding margin. -/

@[expose] public section
namespace UniqueCFT.Entropy.Planar.Patch

open Set Narrow

variable {B P Z : Set ℂ}

theorem mixed_cover (ho : IsOpen B) (hc : CurveCover (frontier B)) (hd : Disjoint B P)
    (hz : IsOpen Z) (hn : Z.Nonempty) (hi : closure (B ∪ P) ⊆ Z)
    (hb : Bornology.IsBounded (B ∪ P)) :
    ∃ u : Patch, B ⊆ u.core ∧ Disjoint u.core P ∧ closure (B ∪ P) ⊆ u.window ∧
      closure u.window ⊆ Z := by
  obtain ⟨i,hi',he⟩ := covers_compact hz hn hi hb.isCompact_closure
  have hw := he.trans i.inside
  rcases B.eq_empty_or_nonempty with h|h
  · subst B
    rw [empty_union] at he hw hb ⊢
    have hs : (i.core \ closure P).Nonempty := by
      by_contra hn'
      have hi'' : i.core ⊆ closure P := fun _ hx => by_contra fun hj => hn' ⟨_,hx,hj⟩
      have hx : IsClosed i.core := (Subset.antisymm hi'' he).symm ▸ isClosed_closure
      have ht : IsClopen i.core := ⟨hx,i.open_core⟩
      exact hb.isCompact_closure.ne_univ ((Subset.antisymm he hi'').trans (ht.eq_univ i.nonempty))
    obtain ⟨j,hj,_⟩ := covers_compact (i.open_core.sdiff isClosed_closure)
      hs (empty_subset _) isCompact_empty
    have hm := (closure_mono j.inside).trans hj
    refine ⟨⟨j.core,i.window,j.nonempty,j.open_core,i.open_window,i.bounded,?_,
      j.core_cover,i.window_cover⟩,empty_subset _,?_,hw,hi'⟩
    · exact hm.trans (sdiff_subset.trans i.inside)
    · exact disjoint_left.mpr fun _ hx hp => (hm (subset_closure hx)).2 (subset_closure hp)
  exact ⟨⟨B,i.window,h,ho,i.open_window,i.bounded,(closure_mono subset_union_left).trans hw,
    hc,i.window_cover⟩,Subset.rfl,hd,hw,hi'⟩

end UniqueCFT.Entropy.Planar.Patch
end

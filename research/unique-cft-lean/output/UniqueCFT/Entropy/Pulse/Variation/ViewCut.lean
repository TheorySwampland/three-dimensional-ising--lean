module

public import UniqueCFT.Entropy.Pulse.Variation.LensRail
public import UniqueCFT.Entropy.Pulse.Variation.Rise

/-! Moving one profile removes exactly the part of the old segment
excluded by the new wedge. To prove the reverse inclusion, the old
segment already gives separation from both end arcs and from the
unchanged side. Only the changed edge needs to be tested. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Pulse.Short Geometry.Wedge PulseWord Set

variable {R h τ k t : ℝ} {l p q r : Path} {s : Speed R h τ k}

theorem view_open (m : Index s p q) (i : Bool) (x c : ℝ) (ht : 0 < t) :
    IsOpen (view p m.val R h τ k i x c t) := by
  have hl : ∀ j, Layer.Lip (m.val j) := m.property.elim (fun h => h.lip) (fun h => h.lip)
  exact (zoomEquiv R i x c ht).isOpenMap _ (middle_regular h τ k p hl).open_body

theorem zoom_side (s : Speed R h τ k) (l p r : Path) (m : Shape) (i : Bool)
    (x c t : ℝ) {y : ℝ} (hy : y ∈ (middlePiece R h τ k p m).span i) :
    zoom R i x c t ((middlePiece R h τ k p m).side i y) =
      profileEdge (skyline s l p r m i x c t) (y-x) := by
  rw [middle_span] at hy
  simp only [zoom,boost,RailPiece.side,middlePiece,orient_twice,sub_self,zero_div,
    sub_sub_cancel,profileEdge,skyline,focus,sub_add_cancel,backdrop_segment s l p r m i hy]

theorem view_changed (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) {m n : Index s p q} {i : Bool}
    (hle : m ≤ n) (hfix : m.val (!i) = n.val (!i)) (x c : ℝ) (ht : 0 < t) :
    view p n.val R h τ k i x c t = view p m.val R h τ k i x c t ∩
      region (skyline s l p r m.val i x c t + rise m.val n.val i x t) := by
  rw [← skyline_add]
  refine Subset.antisymm (subset_inter (image_mono (middle_anti h τ k p hle))
    (view_inside he hw n i x c ht)) ?_
  rintro _ ⟨⟨z,hz,rfl⟩,ha⟩
  refine ⟨z,⟨hz.1,?_⟩,rfl⟩
  rintro u (hu|hu)
  · exact hz.2 _ (Or.inl hu)
  obtain ⟨j,y,hy,rfl⟩ := mem_iUnion.mp hu
  by_cases hji : j = i
  · subst j
    rw [← zoom_spacelike (R := R) i x c ht,zoom_side s l p r n.val i x c t hy]
    exact region_test ha _
  have hn : j = !i := by cases i <;> cases j <;> first | rfl | exact (hji rfl).elim
  subst j
  have hv : (middlePiece R h τ k p n.val).side (!i) y =
      (middlePiece R h τ k p m.val).side (!i) y := by
    simp only [RailPiece.side,middlePiece,hfix]
  rw [hv]
  exact hz.2 _ (Or.inr (mem_iUnion.mpr ⟨!i,mem_image_of_mem _ hy⟩))

end UniqueCFT.Entropy.Pulse.Variation
end

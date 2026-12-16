module

public import UniqueCFT.Model.Loop.StateMask

/-! Parts of a cover which are neither recorded nor already quantum
lie at positive distance from the selected quantum region. On an
active side this follows from the transverse cut, and on an idle
side from separation of the entire covering region. -/

@[expose] public section
namespace UniqueCFT.Entropy.Sweep.Curve.LineCut

open Set Metric Narrow

variable {g : Gate} {C : Bool → Set ℂ} {s : State} {r : Record} {i : Bool}
    {P : Set ℂ}

theorem State.near_gap (hg : g.Cuts P) (hs : CurveCover g.seam) (hw : g.Bounded)
    (he : s.part i = .near) :
    Disjoint (closure (s.area g)) (closure (g.far i)) := by
  have hi := State.lateral (s := s) hg i
  rw [he] at hi
  exact (hg.far_clear hs hw i).symm.mono_left (closure_mono hi)

theorem State.far_gap (hg : g.Cuts P) (hs : CurveCover g.seam) (hw : g.Bounded)
    (hf : s.Fits) (hj : s.joint = false) (i : Bool) :
    Disjoint (closure (s.area g)) (closure (g.near i)) := by
  have he : s.area g ⊆ g.far i ∪ g.far (!i) := by
    intro z hz
    rcases State.cases_area hz with hm|⟨j,hj'⟩
    · simp [hj] at hm
    rcases (hf.resolve_left (by simp [hj])) j with hx|hx
    · rw [hx] at hj'
      exact hj'.elim
    rw [hx] at hj'
    by_cases h : j = i
    · subst j; exact Or.inl hj'
    have hn : j = !i := by cases i <;> cases j <;> simp_all
    subst j
    exact Or.inr hj'
  refine Disjoint.mono_left (closure_mono he) ?_
  rw [closure_union]
  apply disjoint_union_left.mpr
  refine ⟨(hg.far_clear hs hw i).mono_right (closure_mono
    (subset_union_left.trans subset_union_left)),?_⟩
  have hh := hg.far_clear hs hw (!i)
  rw [Bool.not_not] at hh
  exact hh.mono_right (closure_mono
    ((sdiff_subset.trans (hg.keep_inside i)).trans (subset_union_right.trans subset_union_left)))

theorem Record.excess (hc : g.Covering C) (hi : r.present i = true) :
    C i \ closure (s.area g ∪ r.layer g) ⊆
      closure (g.near i) ∪ closure (g.cut i) ∪ closure (g.far i) := by
  rintro z ⟨hz,hn⟩
  have hh := hc.within i hz
  rw [closure_union] at hh
  have hm : g.guard i ⊆ r.layer g := fun _ hw =>
    r.mem_layer.mpr ⟨i,hi,Or.inl hw⟩
  have hw := hh.resolve_left fun he => hn (closure_mono (hm.trans subset_union_right) he)
  rw [← closure_union,← closure_union]
  exact closure_minimal (Gate.wing_closure _ _) isClosed_closure hw

theorem Record.side_gap (hg : g.Cuts P) (hs : CurveCover g.seam) (hw : g.Bounded)
    (hc : g.Covering C) (hf : s.Fits) (ha : r.accepts s) (hi : r.present i = true) :
    Disjoint (closure (s.area g)) (closure (C i \ closure (s.area g ∪ r.layer g))) := by
  have hl := ha i hi
  have hne := Record.excess (s := s) hc hi
  have hcut (hc' : r.sampled i = true) :
      closure (g.cut i) ⊆ closure (s.area g ∪ r.layer g) :=
    closure_mono (fun _ hz => Or.inr (r.mem_layer.mpr ⟨i,hi,Or.inr ⟨hc',hz⟩⟩))
  have hd := s.part_area g i
  cases he : s.part i <;> rw [he] at hl hd
  · have ht : s.area g ⊆ g.joint ∪ g.wing (!i) := by
      have hx := State.lateral (s := s) hg i
      rw [he,Portion.area,empty_union,union_comm] at hx
      exact hx
    exact (hc.apart i).symm.mono (closure_mono ht) (closure_mono sdiff_subset)
  · have hsub : C i \ closure (s.area g ∪ r.layer g) ⊆ closure (g.far i) := by
      intro z hz
      exact (hne hz).resolve_left fun h => hz.2
        (h.elim (fun h => closure_mono (hd.trans subset_union_left) h) (fun h => hcut hl h))
    exact (State.near_gap hg hs hw he).mono_right (closure_minimal hsub isClosed_closure)
  · change r.sampled i = true ∧ s.joint = false at hl
    have hsub : C i \ closure (s.area g ∪ r.layer g) ⊆ closure (g.near i) := by
      intro z hz
      exact ((hne hz).resolve_right fun h => hz.2
        (closure_mono (hd.trans subset_union_left) h)).resolve_right
          (fun h => hz.2 (hcut hl.1 h))
    exact (State.far_gap hg hs hw hf hl.2 i).mono_right (closure_minimal hsub isClosed_closure)
  all_goals
    have hh : g.wing i ⊆ closure (s.area g ∪ r.layer g) := by
      first
      | exact hd.trans (subset_union_left.trans subset_closure)
      | intro z hz
        by_cases h : z ∈ closure (g.cut i)
        · first
          | exact hcut hl h
          | exact closure_mono (subset_union_right.trans (hd.trans subset_union_left)) h
        first
        | exact subset_closure (Or.inl (hd ⟨hz,h⟩))
        | exact subset_closure (Or.inl (hd (Or.inl ⟨hz,h⟩)))
    have hu : C i ⊆ closure (s.area g ∪ r.layer g) := by
      apply (hc.within i).trans
      apply closure_minimal _ isClosed_closure
      exact union_subset (fun _ hz => subset_closure
        (Or.inr (r.mem_layer.mpr ⟨i,hi,Or.inl hz⟩))) hh
    rw [sdiff_eq_empty.mpr hu,closure_empty]
    exact disjoint_empty _

theorem Record.gap (hg : g.Cuts P) (hs : CurveCover g.seam) (hw : g.Bounded)
    (hc : g.Covering C) (hf : s.Fits) (ha : r.accepts s) :
    Disjoint (closure (s.area g))
      (closure (r.choice.region C \ closure (s.area g ∪ r.layer g))) := by
  have hx (i : Bool) (hi : r.present i = true) := Record.side_gap hg hs hw hc hf ha hi
  cases r
  · simp [choice,CoverChoice.region]
  · exact hx false rfl
  all_goals
    change Disjoint _ (closure ((C false ∪ C true) \ _))
    rw [union_sdiff_distrib,closure_union]
    exact disjoint_union_right.mpr ⟨hx false rfl,hx true rfl⟩

end UniqueCFT.Entropy.Sweep.Curve.LineCut

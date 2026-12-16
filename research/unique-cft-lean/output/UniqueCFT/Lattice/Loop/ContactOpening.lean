module

public import UniqueCFT.Lattice.Loop.ContactTightGate
public import UniqueCFT.Lattice.Curve.RegionInner

/-! Boundary and boundedness conditions for returning a channel.
The narrowed arms are covered too, because every point removed from
an old arm belongs to the new exterior or to its boundary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Set Metric Narrow Bornology

variable {p : LineCut} {A B E H U V : Set ℂ} {z : ℂ} {i : Bool}

theorem opening_cover_of_subset (hs : A ⊆ U ∪ (B \ H) ∪ E)
    (hu : CurveCover (frontier U)) (hb : CurveCover (frontier B))
    (hh : CurveCover (frontier H)) (he : CurveCover E) :
    CurveCover (interior A \ (interior B \ closure (interior H) ∪ interior U)) := by
  refine (((hu.union hb).union hh).union he).mono ?_
  intro z hz
  rcases hs (interior_subset hz.1) with (h|h)|h
  · exact Or.inl (Or.inl (Or.inl ⟨subset_closure h,fun hi => hz.2 (Or.inr hi)⟩))
  · by_cases hc : z ∈ closure (interior H)
    · exact Or.inl (Or.inr ⟨closure_mono interior_subset hc,fun hi => h.2 (interior_subset hi)⟩)
    exact Or.inl (Or.inl (Or.inr ⟨subset_closure h.1,fun hi => hz.2 (Or.inl ⟨hi,hc⟩)⟩))
  exact Or.inr h

namespace LineCut.Valid
variable (h : p.Valid)
include h

theorem opening_bound (i : Bool) : IsBounded (interior (p.wing i)) :=
  isBounded_iff_forall_norm_le.mpr ⟨p.R,fun _ hz => h.support_le (interior_subset hz).1⟩

theorem opening_subset (i : Bool) :
    p.wing i ⊆ (if i then p.V else p.U) ∪ (p.B \ p.hole) := by
  intro z hz
  rcases hz.1 with (hu|hv)|hb
  · cases i
    · exact Or.inl hu
    exact ((h.inlet _ hu).not_ge (neg_pos.mp hz.2.2).le).elim
  · cases i
    · exact ((h.outlet _ hv).not_ge hz.2.2.le).elim
    exact Or.inl hv
  exact Or.inr hb

theorem opening_cover (hb : CurveCover (frontier p.B)) (hh : CurveCover (frontier p.hole))
    (hu : CurveCover (frontier p.U)) (hv : CurveCover (frontier p.V)) (i : Bool) :
    CurveCover (interior (p.wing i) \
      (interior p.B \ closure (interior p.hole) ∪ interior (if i then p.V else p.U))) :=
  opening_cover_of_subset ((h.opening_subset i).trans subset_union_left)
    (by cases i; exact hu; exact hv) hb hh CurveCover.empty

end LineCut.Valid
end UniqueCFT.Entropy.Sweep.Curve

namespace UniqueCFT.Entropy.Sweep.ArcLoop.Reverse.Size

open Set Metric Narrow Bornology Curve
variable {m L ρ r : ℝ} {o i : Bool} (s : Size L ρ r)

theorem opening_bound (m : ℝ) (o i : Bool) : IsBounded ((s.tightGate m o).inner.wing i) :=
  (s.valid m o).opening_bound i

theorem opening_subset (m : ℝ) (o i : Bool) :
    (s.tightGate m o).wing i ⊆ tightPiece m L ρ o i ∪
      ((closure (tightWhole m L ρ o))ᶜ \ hole m L ρ r o) ∪ frontier (tightWhole m L ρ o) := by
  intro z hz
  have ha := (s.valid m o).opening_subset i hz
  have h' : z ∈ innerPiece m L ρ o i ∪ (outside m L ρ o \ hole m L ρ r o) := by
    cases i <;> exact ha
  rcases h' with hu|hb
  · by_cases he : z ∈ closure (tightWhole m L ρ o)
    · by_cases ht : z ∈ tightWhole m L ρ o
      · left
        left
        rcases ht with (hl|hb)|hr
        · cases i
          · exact hl
          exact (disjoint_left.mp (inner_gap m L ρ o) hl.1 hu).elim
        · exact (disjoint_left.mp (inner_disjoint m L ρ o i) hu hb).elim
        cases i
        · exact (disjoint_left.mp (inner_gap m L ρ o) hu hr.1).elim
        exact hr
      exact Or.inr ⟨he,fun hi => ht (interior_subset hi)⟩
    exact Or.inl (Or.inr ⟨he,fun h => h.1 (subset_closure (piece_whole hu))⟩)
  exact Or.inl (Or.inr ⟨fun h => hb.1 (closure_mono (tightWhole_sub _ _ _ _) h),hb.2⟩)

theorem opening_cover (m : ℝ) (o i : Bool) :
    CurveCover ((s.tightGate m o).inner.wing i \
      (interior (closure (tightWhole m L ρ o))ᶜ \ closure ((s.tightGate m o).inner.hole) ∪
        interior (tightPiece m L ρ o i))) := by
  have hs := tightWhole_cover (m := m) s.range s.pos s.small o
  apply opening_cover_of_subset (s.opening_subset m o i)
    (tightPiece_cover s.range s.pos s.small o i) _ (s.hole_cover m o) hs
  rw [frontier_compl]
  exact hs.mono frontier_closure_subset

end UniqueCFT.Entropy.Sweep.ArcLoop.Reverse.Size
end

module

public import UniqueCFT.Model.Loop.RecordMask
public import UniqueCFT.Lattice.Curve.GuardCover
public import UniqueCFT.Model.Loop.GateWindow
import Mathlib.Tactic.Linarith

/-! The two open covering regions contain their respective records.
Any excess lies in the closure of the corresponding wing, and each
cover stays a positive distance from the opposite side and joint. -/

@[expose] public section
namespace UniqueCFT.Entropy.Sweep.Curve

open Set Metric Narrow

namespace Gate

structure Covering (g : Gate) (C : Bool → Set ℂ) : Prop where
  region : ∀ i, Region (C i)
  record : ∀ i, g.mark i ⊆ C i
  within : ∀ i, C i ⊆ closure (g.guard i ∪ g.wing i)
  apart : ∀ i, Disjoint (closure (C i)) (closure (g.joint ∪ g.wing (!i)))

variable {g : Gate} {P : Set ℂ}

theorem Cuts.far_clear (hg : g.Cuts P) (hs : CurveCover g.seam) (hw : g.Bounded) (i : Bool) :
    Disjoint (closure (g.far i)) (closure (g.near i ∪ g.wing (!i) ∪ g.joint)) := by
  have hi : g.near i ⊆ g.keep i \ g.cut i :=
    sdiff_subset_sdiff_right subset_closure
  have hu : g.far i ⊆ g.wing i \ g.keep i :=
    sdiff_subset_sdiff_right subset_closure
  have hv : g.separated (g.far i) (g.near i ∪ g.wing (!i) ∪ g.joint) := by
    have hx := (hg.far_free i).restrict
      (union_subset_union (union_subset_union hi Subset.rfl) Subset.rfl)
    rcases hx with hx|hx
    · exact Or.inl fun _ hz => hx _ (hu hz)
    exact Or.inr fun z hz h => ⟨(hx z hz h).1,fun _ hy => (hx z hz h).2 _ (hu hy)⟩
  exact hv.closure hs (hw.far i).isOpen
    (((hw.near i).union (hw.wing (!i))).union hw.joint).isOpen

theorem wing_closure (g : Gate) (i : Bool) :
    g.wing i ⊆ closure (g.near i ∪ g.cut i ∪ g.far i) := by
  have hh : g.keep i ⊆ closure (g.near i ∪ g.cut i) := by
    intro z hz
    by_cases he : z ∈ closure (g.cut i)
    · exact closure_mono subset_union_right he
    exact subset_closure (Or.inl ⟨hz,he⟩)
  intro z hz
  by_cases he : z ∈ closure (g.keep i)
  · exact closure_mono subset_union_left (closure_minimal hh isClosed_closure he)
  exact subset_closure (Or.inr ⟨hz,he⟩)

end Gate

namespace LineCut

variable {p : LineCut} {C : Bool → Set ℂ}

theorem Protect.guard_wing (h : p.Valid) (hc : p.Protect C) (i : Bool) :
    C i ⊆ (p.gateWith C).guard i ∪ p.wing i := by
  intro z hz
  by_cases he : z ∈ p.wing i
  · exact Or.inr he
  refine Or.inl ⟨hz,fun hu => ?_⟩
  have hm : z ∈ p.wing (!i) ∪ p.joint := by
    rcases hu with h|h
    · cases i
      · exact Or.inl (h.resolve_left he)
      exact Or.inl (h.resolve_right he)
    exact Or.inr h
  linarith only [hc.side hz,h.small_coord hm,p.positive]

theorem Protect.covering (h : p.Valid) (hc : p.Protect C) (ho : ∀ i, IsOpen (C i))
    (hr : p.gate.Regions) : (p.gateWith C).inner.Covering C := by
  have hh := h.regionsWith hc hr
  refine ⟨fun i => ⟨ho i,hc.bounded i,hc.curve i⟩,?_,?_,?_⟩
  · intro i z hz
    rcases hz with hx|hx
    · exact hc.inner i (self_subset_thickening p.positive _ (interior_subset hx))
    exact (interior_subset (s := (p.gateWith C).guard i) hx).1
  · intro i
    have hu := closure_without_seam (ho i) (((hh.guard i).1).union (hh.wing i))
    refine subset_closure.trans (hu.trans (closure_mono ?_))
    rintro z ⟨hz,hn⟩
    rcases hc.guard_wing h i hz with hv|hv
    · exact Or.inl (by_contra fun he => hn (Or.inl ⟨subset_closure hv,he⟩))
    exact Or.inr (by_contra fun he => hn (Or.inr ⟨subset_closure hv,he⟩))
  intro i
  have h₁ : closure (C i) ⊆ {z | p.ρ+p.δ ≤ p.coord i z} :=
    closure_minimal (fun _ hz => hc.side hz) (isClosed_le continuous_const (p.continuous_coord i))
  have h₂ : closure ((p.gateWith C).inner.joint ∪ (p.gateWith C).inner.wing (!i)) ⊆
      {z | p.coord i z ≤ p.ρ} := by
    refine closure_minimal ?_ (isClosed_le (p.continuous_coord i) continuous_const)
    rintro z (hz|hz)
    · exact h.small_coord (Or.inr ((p.gateWith C).inner_joint_subset hz))
    exact h.small_coord (Or.inl (interior_subset hz))
  refine disjoint_left.mpr fun z hz hw => ?_
  exact (not_le_of_gt (lt_add_of_pos_right p.ρ p.positive)) (le_trans (h₁ hz) (h₂ hw))

end LineCut
end UniqueCFT.Entropy.Sweep.Curve

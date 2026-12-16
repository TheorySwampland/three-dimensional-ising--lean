module

public import UniqueCFT.Lattice.Curve.SeparatorCut
import Mathlib.Tactic.Linarith

/-! A short open neighborhood of the transverse cut protects
its two ends. The exterior part of this neighborhood is recorded
before measuring the cut itself. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.Separator

open Set Filter Metric Geometry.Kelvin
open scoped Topology

variable {P B U V : Set ℂ} {r : ℝ}

variable {S : Separator P B U V} {i j : Fin S.count} {z : ℂ} {b : Bool}

def tents (S : Separator P B U V) (r : ℝ) := ⋃ i, closedBall (S.p i) (4*r)

theorem tents_compact (S : Separator P B U V) (r : ℝ) : IsCompact (S.tents r) :=
  isCompact_iUnion fun _ => isCompact_closedBall _ _

namespace Channel

variable (g : S.Channel r)

theorem buffer_exists (b : Bool) : ∃ T, IsOpen T ∧ closure (g.cut b) ⊆ T ∧
    closure T ⊆ S.allPads r b :=
  normal_exists_closure_subset isClosed_closure (S.pads_open r b) (g.cut_pads b)

def buffer (b : Bool) := Classical.choose (g.buffer_exists b)

theorem buffer_open (b : Bool) : IsOpen (g.buffer b) :=
  (Classical.choose_spec (g.buffer_exists b)).1

theorem buffer_inside (b : Bool) : closure (g.buffer b) ⊆ S.allPads r b :=
  (Classical.choose_spec (g.buffer_exists b)).2.2

def shield (b : Bool) := g.buffer b \ (g.wing false ∪ g.wing true ∪ S.allStones r)

theorem shield_inside (b : Bool) : closure (g.shield b) ⊆ S.allPads r b :=
  (closure_mono sdiff_subset).trans (g.buffer_inside b)

theorem shields : Disjoint (g.shield false) (g.shield true) :=
  g.toScale.pads_disjoint.mono (subset_closure.trans (g.shield_inside _))
    (subset_closure.trans (g.shield_inside _))

theorem shield_gap (b : Bool) :
    Disjoint (closure (g.shield b)) (closure (g.wing (!b) ∪ S.allStones r)) :=
  (g.pads_far b).mono_left (g.shield_inside b)

theorem cut_gap (b : Bool) :
    Disjoint (closure (g.cut b)) (closure (g.shield b ∪ g.wing b)ᶜ) := by
  have hh : g.buffer b ⊆ g.shield b ∪ g.wing b := by
    intro z hz
    by_cases hw : z ∈ g.wing b
    · exact .inr hw
    refine .inl ⟨hz,?_⟩
    intro h
    apply disjoint_left.mp (g.pads_far b) (g.buffer_inside b (subset_closure hz))
    apply subset_closure
    rcases h with h|h
    · left
      cases b
      · exact h.resolve_left hw
      exact h.resolve_right hw
    exact .inr h
  rw [closure_compl]
  exact disjoint_left.mpr fun _ hz hw => hw
    (interior_maximal hh (g.buffer_open b) ((Classical.choose_spec (g.buffer_exists b)).2.1 hz))

theorem keep_sub (b : Bool) : g.keep b ⊆ S.tents r := by
  intro z hz
  obtain ⟨i,hi,_⟩ := mem_iUnion.mp hz.2
  exact mem_iUnion.mpr ⟨i,mem_closedBall.mpr hi.le⟩

theorem shield_sub (b : Bool) : g.shield b ⊆ S.tents r := by
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp (g.shield_inside b (subset_closure hz))
  exact mem_iUnion.mpr ⟨i,mem_closedBall.mpr (pad_bounds hi).le⟩

theorem restore_sub (b : Bool) : g.keep b ∪ g.shield b ⊆ S.tents r :=
  union_subset (g.keep_sub b) (g.shield_sub b)

theorem wing_bounded (hB : Bornology.IsBounded B) (hU : Bornology.IsBounded U) :
    Bornology.IsBounded (g.wing false) := by
  refine (hU.union hB).subset ?_
  rintro z ⟨(hu|hv)|hb,_,hz⟩
  · exact .inl hu
  · exact False.elim ((S.negative _ (subset_closure hv)).asymm hz)
  exact .inr hb.1

end Channel

namespace Scale

variable (g : S.Scale r)

include g

theorem prior_gap : Disjoint (closure P) (S.tents r) := by
  refine disjoint_left.mpr ?_
  intro z hz hw
  obtain ⟨i,hi⟩ := mem_iUnion.mp hw
  apply g.clear i _ ((mem_closedBall.mp hi).trans (by linarith only [g.pos]))
  exact closure_mono (subset_union_left.trans subset_union_left) hz

theorem stone_bound : S.allStones r ⊆ S.tents r := by
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨i,mem_closedBall.mpr
    ((stone_bounds g.pos (subset_closure hi)).1.trans (by linarith only [g.pos]))⟩

end Scale

end UniqueCFT.Entropy.Sweep.Curve.Separator
end

module

public import UniqueCFT.Lattice.Loop.ContactGrowth
import Mathlib.Tactic.Linarith

/-!
The uncut part of the board grows strictly as the common width
increases and the transverse width of the opening decreases. The
support contains all old material either through the side of the strip
or through one of the two radial bridges.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Board

open Set Metric Curve Reverse

variable {p q : Board} {z : ℂ} {o : Bool} {c c' : ℝ}

def sheet (p : Board) := p.U ∪ p.V ∪ p.E

def bandClosed (p : Board) (o : Bool) : Set ℂ :=
  {z | p.D-3*p.ρ/2 ≤ height p.m o z} ∪
    (closure (outerBase p.m p.D p.ρ o) ∪ {z | p.innerClosed o z})

def outerSide (p : Board) (c : ℝ) :=
  {z | c ≤ |side p.m z|} ∪
    ({z | |side p.m z| ≤ 2*p.ρ} ∩ ⋃ o ∈ {o | p.active o}, p.bandClosed o)

def innerSide (p : Board) (c : ℝ) :=
  {z | c < |side p.m z|} ∪ {z | p.retained z}

theorem outer_closed (p : Board) (c : ℝ) : IsClosed (p.outerSide c) := by
  refine (isClosed_le continuous_const (side_continuous p.m).abs).union
    ((isClosed_le (side_continuous p.m).abs continuous_const).inter ?_)
  exact (Set.toFinite {o | p.active o}).isClosed_biUnion fun o _ =>
    (isClosed_le continuous_const (lines_height _ o).cont).union
      (isClosed_closure.union (p.inner_closed o))

theorem inner_opened (p : Board) (c : ℝ) : IsOpen (p.innerSide c) := by
  apply (isOpen_lt continuous_const (side_continuous p.m).abs).union
  have he : {z | p.retained z} = ⋃ o ∈ {o | p.active o},
      {z | p.D-3*p.ρ/2 < height p.m o z} ∪
        (outerBase p.m p.D p.ρ o ∪ {z | p.innerBand o z}) := by
    ext
    simp only [retained,mem_ofPred_eq,mem_iUnion,mem_union,exists_prop]
  rw [he]
  exact isOpen_iUnion fun o => isOpen_iUnion fun _ =>
    (isOpen_lt continuous_const (lines_height _ o).cont).union
      ((outer_windows p.pos p.m p.D o).base.union (p.inner_open o))

theorem trim_sheet (p : Board) (c : ℝ) : (p.trimmed c).support ⊆ p.sheet :=
  union_subset_union Subset.rfl sdiff_subset

theorem trim_upper (hc : c < 2*p.ρ) : (p.trimmed c).support ⊆ p.outerSide c := by
  intro z hz
  by_cases hx : c ≤ |side p.m z|
  · exact Or.inl hx
  have ht := lt_of_not_ge hx
  have he := ht.trans hc
  rcases hz with (hz|hz)|hz
  · exact (he.not_ge ((p.first z hz).1.trans (le_abs_self _))).elim
  · exfalso
    linarith only [(p.second z hz).1,(abs_lt.mp he).1]
  have hr : p.retained z := by_contra fun hn => hz.2 ⟨⟨hz.1,he,hn⟩,ht⟩
  obtain ⟨o,ho,hy⟩ := hr
  refine Or.inr ⟨he.le,mem_iUnion₂.mpr ⟨o,ho,?_⟩⟩
  rcases hy with hy|hy|hy
  · exact Or.inl hy.le
  · exact Or.inr (Or.inl (subset_closure hy))
  exact Or.inr (Or.inr ⟨hy.1.le,hy.2.le⟩)

theorem trim_lower (p : Board) (c : ℝ) :
    interior (closure p.sheet) ∩ p.innerSide c ⊆ interior (closure (p.trimmed c).support) := by
  have hi : p.sheet ⊆ closure (p.trimmed c).support ∪ (p.innerSide c)ᶜ := by
    intro z hz
    by_cases ha : z ∈ p.innerSide c
    · left
      apply subset_closure
      rcases hz with hz|hz
      · exact Or.inl hz
      exact Or.inr ⟨hz,fun he => ha.elim (fun ht => (show c < |side p.m z| from ht).asymm he.2) he.1.2.2⟩
    exact Or.inr ha
  have ht := closure_minimal hi
    (isClosed_closure.union (p.inner_opened c).isClosed_compl)
  apply interior_maximal _ (isOpen_interior.inter (p.inner_opened c))
  exact fun _ hz => (ht (interior_subset hz.1)).resolve_right (fun he => he hz.2)

namespace Growth

variable (g : Growth p q)
include g

theorem advances (hc : c' < c) : p.outerSide c ⊆ q.innerSide c' := by
  intro z hz
  rcases hz with hz|⟨hx,hz⟩
  · exact Or.inl (by rw [← g.angle]; exact hc.trans_le hz)
  obtain ⟨o,ho,hz⟩ := mem_iUnion₂.mp hz
  refine Or.inr ⟨o,g.active ho,?_⟩
  rcases hz with hz|hz|hz
  · left
    change p.D-3*p.ρ/2 ≤ height p.m o z at hz
    rw [← g.angle]
    linarith only [hz,g.outward,g.increasing]
  · exact Or.inr (Or.inl (g.outer hz))
  exact Or.inr (Or.inr (g.inner hx hz))

theorem support (hc : c' < c) (hu : c < 2*p.ρ)
    (hw : closure p.sheet ⊆ interior (closure q.sheet)) :
    closure (p.trimmed c).support ⊆ interior (closure (q.trimmed c').support) := by
  have ht := closure_minimal (trim_upper hu) (p.outer_closed c)
  exact fun _ hz => q.trim_lower c'
    ⟨hw (closure_mono (p.trim_sheet c) hz),g.advances hc (ht hz)⟩

end Growth
end UniqueCFT.Entropy.Sweep.ArcLoop.Board
end

module

public import UniqueCFT.Lattice.Curve.SeparatorWing
import Mathlib.Tactic.Linarith

/-! After the cut is removed the distant part of a wing has
positive distance from the opposite wing, the central disks and
the retained near part. One of these two sides is bounded. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.Separator

open Set Filter Metric Geometry.Kelvin
open scoped Topology

variable {P B U V : Set ℂ} {r : ℝ}

variable {S : Separator P B U V} {i j : Fin S.count} {z : ℂ} {b : Bool}

namespace Channel

variable (g : S.Channel r)

theorem closed_sign (hz : z ∈ closure (g.wing b)) : 0 ≤ orient b (S.s z) := by
  have hc : Continuous (fun w => orient b (S.s w)) := by
    cases b
    · exact S.cont
    exact S.cont.neg
  exact closure_minimal
    (show g.wing b ⊆ {w | 0 ≤ orient b (S.s w)} from fun _ h =>
      (show 0 < orient b (S.s _) from h.2.2).le) (isClosed_le continuous_const hc) hz

theorem distance_keep (hz : z ∈ g.support) (hn : dist z (S.p i) < 4*r)
    (hx : |S.x i z| < 3*r/2) : dist z (S.p i) ≤ 7*r/2 := by
  obtain ⟨ha,hb⟩ := g.strip hz hn.le
  rw [S.abs_x] at hx
  rw [← S.norm_q]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [abs_of_neg hb]
  linarith only [hx,ha]

theorem compact_strip {T : Set ℂ} {d : ℝ} (hd : d ≤ 3*r/2) (ht : T ⊆ g.wing b)
    (hi : T ⊆ g.zone d) (hz : z ∈ closure T) :
    ∃ i, dist z (S.p i) ≤ 7*r/2 ∧ |S.x i z| ≤ d := by
  let F (i : Fin S.count) := closedBall (S.p i) (7*r/2) ∩ {w | |S.x i w| ≤ d}
  have hc : IsClosed (⋃ i, F i) := isClosed_iUnion_of_finite fun i =>
    isClosed_closedBall.inter (isClosed_le (S.continuous_x i).abs continuous_const)
  have hh : T ⊆ ⋃ i, F i := by
    intro w hw
    obtain ⟨j,hj,hx⟩ := mem_iUnion.mp (hi hw)
    exact mem_iUnion.mpr ⟨j,mem_closedBall.mpr
      (g.distance_keep (ht hw).1 hj (hx.trans_le hd)),hx.le⟩
  exact mem_iUnion.mp (closure_minimal hh hc hz)

theorem far_excludes (hz : z ∈ closure (g.wing b \ g.keep b)) :
    z ∉ g.zone (3*r/2) :=
  closure_minimal (show g.wing b \ g.keep b ⊆ (g.zone (3*r/2))ᶜ from
    fun _ h hs => h.2 ⟨h.1,hs⟩) (g.zone_open _).isClosed_compl hz

theorem far_opposite (hz : z ∈ closure (g.wing b \ g.keep b))
    (hw : z ∈ closure (g.wing (!b))) : False := by
  have hi := g.closed_sign (closure_mono sdiff_subset hz)
  have hj := g.closed_sign hw
  rw [orient_not] at hj
  have he : orient b (S.s z) = 0 := le_antisymm (neg_nonneg.mp hj) hi
  have hs : S.s z = 0 := by cases b <;> simpa [orient] using he
  obtain ⟨i,hn⟩ := g.on_axis (closure_mono
    (show g.wing b \ g.keep b ⊆ g.support from fun _ h => h.1.1) hz) hs
  apply g.far_excludes hz
  have hx := Complex.abs_re_le_norm (S.q i z)
  rw [S.norm_q,← S.abs_x] at hx
  exact mem_iUnion.mpr ⟨i,by linarith only [hn,g.pos],by linarith only [hx,hn,g.pos]⟩

theorem far_gap (b : Bool) :
    Disjoint (closure (g.wing b \ g.keep b))
      (closure ((g.keep b \ g.cut b) ∪ g.wing (!b) ∪ S.allStones r)) := by
  rw [closure_union,closure_union]
  apply disjoint_left.mpr
  rintro z hz ((hw|hw)|hw)
  · have hh : g.keep b \ g.cut b ⊆ g.zone (5*r/4) := fun _ h =>
      by_contra fun h' => h.2 ⟨h.1,h'⟩
    obtain ⟨i,hn,hx⟩ := g.compact_strip (T := g.keep b \ g.cut b) (b := b) (by linarith only [g.pos])
      (fun _ h => h.1.1) hh hw
    exact g.far_excludes hz (mem_iUnion.mpr ⟨i,by linarith only [g.pos,hn],
      by linarith only [g.pos,hx]⟩)
  · exact g.far_opposite hz hw
  rw [allStones,closure_iUnion_of_finite] at hw
  obtain ⟨i,hi⟩ := mem_iUnion.mp hw
  obtain ⟨hn,hx⟩ := stone_bounds g.pos hi
  exact g.far_excludes hz (mem_iUnion.mpr ⟨i,by linarith only [g.pos,hn],
    by linarith only [g.pos,hx]⟩)

end Channel

end UniqueCFT.Entropy.Sweep.Curve.Separator
end

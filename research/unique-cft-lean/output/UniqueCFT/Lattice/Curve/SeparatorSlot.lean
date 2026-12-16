module

public import UniqueCFT.Lattice.Curve.SeparatorPiece
import Mathlib.Topology.Separation.Regular
import Mathlib.Tactic.Linarith

/-! Open a channel along the separator away from the crossings.
A coincident prior record remains part of the safe region. The
interior disks will be retained in full at the end. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.Separator

open Set Filter Metric Geometry.Kelvin
open scoped Topology

variable {P B U V : Set ℂ} {r : ℝ}

variable {S : Separator P B U V} {i j : Fin S.count} {z : ℂ} {b : Bool}

structure Channel (S : Separator P B U V) (r : ℝ) extends S.Scale r where
  H : Set ℂ
  opened : IsOpen H
  inside : closure H ⊆ interior (P ∪ (U ∪ B) ∪ S.seam)
  near : ∀ z ∈ closure B, S.s z = 0 → z ∉ H → ∃ i, dist z (S.p i) < r
  bottom : ∀ i z, dist z (S.p i) ≤ 4*r → z ∉ H →
    -2*r + (S.q i z).re^2/(20*r) < (S.q i z).im

theorem Scale.channel (g : S.Scale r) (ho : IsOpen B) : Nonempty (S.Channel r) := by
  let D := (closure B ∩ {z | S.s z = 0}) \ ⋃ i, ball (S.p i) r
  let F (i : Fin S.count) := closedBall (S.p i) (4*r) ∩
    {z | (S.q i z).im ≤ -2*r + (S.q i z).re^2/(20*r)}
  have hd : IsClosed D := (isClosed_closure.inter (isClosed_eq S.cont continuous_const)).sdiff
    (isOpen_iUnion fun _ => isOpen_ball)
  have hf (i) : IsClosed (F i) := by
    have hq := S.continuous_q i
    exact isClosed_closedBall.inter (isClosed_le (Complex.continuous_im.comp hq)
      (continuous_const.add (((Complex.continuous_re.comp hq).pow 2).div_const _)))
  have hsub : D ∪ ⋃ i, F i ⊆ interior (P ∪ (U ∪ B) ∪ S.seam) := by
    rintro z (hz|hz)
    · refine (S.wall z hz.1.1 hz.1.2).resolve_right ?_
      rintro ⟨i,rfl⟩
      exact hz.2 (mem_iUnion.mpr ⟨i,mem_ball_self g.pos⟩)
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    have hn : ‖S.q i z‖ ≤ 5*r := by
      rw [S.norm_q]
      exact (mem_closedBall.mp hi.1).trans (by linarith only [g.pos])
    have hb := (S.mem_local i z).mp ((g.guard i).bottom hn hi.2)
    exact interior_maximal
      (show B ⊆ P ∪ (U ∪ B) ∪ S.seam from fun _ h => .inl (.inr (.inr h))) ho hb
  obtain ⟨H,hH,hg,hi⟩ := normal_exists_closure_subset
    (hd.union (isClosed_iUnion_of_finite hf)) isOpen_interior hsub
  refine ⟨g,H,hH,hi,?_,?_⟩
  · intro z hz he hn
    have hm : z ∈ ⋃ i, ball (S.p i) r := by_contra fun hh => hn (hg (.inl ⟨⟨hz,he⟩,hh⟩))
    exact mem_iUnion.mp hm
  intro i z hz hn
  exact lt_of_not_ge fun hh => hn (hg (.inr (mem_iUnion.mpr ⟨i,mem_closedBall.mpr hz,hh⟩)))

namespace Channel

variable (g : S.Channel r)

def support := U ∪ V ∪ (B \ g.H)

def hole := (B ∩ g.H) \ S.allStones r

def wing (b : Bool) := {z ∈ g.support | z ∉ S.allStones r ∧ 0 < orient b (S.s z)}

def zone (_g : S.Channel r) (d : ℝ) := ⋃ i, {z | dist z (S.p i) < 4*r ∧ |S.x i z| < d}

def keep (b : Bool) := g.wing b ∩ g.zone (3*r/2)

def cut (b : Bool) := g.keep b \ g.zone (5*r/4)

theorem zone_open (d : ℝ) : IsOpen (g.zone d) :=
  isOpen_iUnion fun _ => isOpen_ball.inter (isOpen_lt (S.continuous_x _).abs continuous_const)

theorem hole_sub : g.hole ⊆ B := fun _ hz => hz.1.1

theorem wings : Disjoint (g.wing false) (g.wing true) :=
  disjoint_left.mpr fun _ hz hw =>
    (show 0 < S.s _ from hz.2.2).not_ge (neg_pos.mp (show 0 < - S.s _ from hw.2.2)).le

theorem away : Disjoint (closure g.hole) (closure ((P ∪ (U ∪ B))ᶜ \ S.seam)) := by
  have he : (P ∪ (U ∪ B))ᶜ \ S.seam = (P ∪ (U ∪ B) ∪ S.seam)ᶜ := by
    simp only [compl_union,sdiff_eq]
  rw [he,closure_compl]
  exact disjoint_left.mpr fun _ hz hw => hw (g.inside
    (closure_mono (show g.hole ⊆ g.H from fun _ h => h.1.2) hz))

end Channel

end UniqueCFT.Entropy.Sweep.Curve.Separator
end

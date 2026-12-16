module

public import UniqueCFT.Lattice.Curve.SeparatorGap
import Mathlib.Tactic.Linarith

/-! The closure of each transverse cut lies strictly inside the
straight arm, even where the original boundary crosses the cut. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.Separator

open Set Filter Metric Geometry.Kelvin
open scoped Topology

variable {P B U V : Set ℂ} {r : ℝ}

variable {S : Separator P B U V} {i j : Fin S.count} {z : ℂ} {b : Bool}

namespace Channel

variable (g : S.Channel r)

def band (i : Fin S.count) := {w : ℂ | dist w (S.p i) ≤ 7*r/2 ∧
  5*r/4 ≤ |S.x i w| ∧ |S.x i w| ≤ 3*r/2 ∧
  4*g.δ i ≤ -(S.q i w).im ∧ 4*g.δ i ≤ (S.q i w).im + 2*r}

theorem band_closed (i : Fin S.count) : IsClosed (g.band i) := by
  have hx := (S.continuous_x i).abs
  have hy := Complex.continuous_im.comp (S.continuous_q i)
  exact (isClosed_le (continuous_id'.dist continuous_const) continuous_const).inter
    ((isClosed_le continuous_const hx).inter ((isClosed_le hx continuous_const).inter
      ((isClosed_le continuous_const hy.neg).inter
        (isClosed_le continuous_const (hy.add continuous_const)))))

theorem cut_band (b : Bool) : closure (g.cut b) ⊆ ⋃ i, g.band i := by
  refine closure_minimal ?_ (isClosed_iUnion_of_finite g.band_closed)
  intro z hz
  obtain ⟨i,hi,hx⟩ := mem_iUnion.mp hz.1.2
  have hl : 5*r/4 ≤ |S.x i z| := le_of_not_gt fun hh =>
    hz.2 (mem_iUnion.mpr ⟨i,hi,hh⟩)
  have hm := g.active hz.1.1.1 hi.le
  refine mem_iUnion.mpr ⟨i,g.distance_keep hz.1.1.1 hi hx,hl,hx.le,?_⟩
  rw [S.abs_x] at hx hl
  exact (g.guard i).margin ((S.mem_local i z).mpr hm.1)
    ((S.norm_q i z).trans_le (by linarith only [hi,g.pos])) hl hx.le hm.2.1

theorem cut_pads (b : Bool) : closure (g.cut b) ⊆ S.allPads r b := by
  intro z hz
  obtain ⟨i,hi,hl,hh,hm,hn⟩ := mem_iUnion.mp (g.cut_band b hz)
  have hpos := (g.guard i).gap
  have hs := g.closed_sign (b := b) (closure_mono
    (show g.cut b ⊆ g.wing b from fun _ h => h.1.1) hz)
  have hsg : 0 < orient b (S.x i z) := by
    have h₀ : 0 < |orient b (S.x i z)| := by
      rw [abs_orient]
      linarith only [g.pos,hl]
    rcases abs_pos.mp h₀ |>.lt_or_gt with h|h
    · rw [← neg_pos,← orient_not,← g.sign_iff (i := i) (z := z) (!b) (by linarith only [hi,g.pos]),
        orient_not,neg_pos] at h
      exact (h.not_ge hs).elim
    exact h
  refine mem_iUnion.mpr ⟨i,hsg,by linarith only [g.pos,hh],by linarith only [hn,hpos],
    by linarith only [hm,hpos],?_⟩
  apply lt_of_lt_of_le _ (Complex.abs_re_le_norm _)
  rw [Complex.add_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero,← S.abs_x]
  linarith only [g.pos,hl]

theorem pads_far (b : Bool) :
    Disjoint (S.allPads r b) (closure (g.wing (!b) ∪ S.allStones r)) := by
  apply Disjoint.closure_right _ (S.pads_open r b)
  apply disjoint_left.mpr
  intro z hz hw
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  have hx := pad_bounds hi
  rcases hw with hw|hw
  · have hh := (g.sign_iff b (i := i) (by linarith only [hx,g.pos])).mpr hi.1
    have hn := hw.2.2
    rw [orient_not,neg_pos] at hn
    exact hn.not_ge hh.le
  obtain ⟨j,hj⟩ := mem_iUnion.mp hw
  have hy := (stone_bounds g.pos (subset_closure hj)).1
  have he : i = j := g.toScale.common (by linarith only [hx,g.pos]) (by linarith only [hy,g.pos])
  subst j
  exact hi.2.2.2.2.not_ge (show ‖S.q i z + (r:ℂ)*Complex.I‖ < r from hj).le

end Channel

end UniqueCFT.Entropy.Sweep.Curve.Separator
end

module

public import UniqueCFT.Geometry.Pulse.Short.Gate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At the next scale the test can use a pair on which just the
previous change was made. This avoids any estimate for the sum of the
slopes of earlier cutoffs. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short

variable {a L ε m M x : ℝ} {i : Rails.GuardedPair a L} {f g : ℝ → ℝ}

namespace Tracks

variable (t : Tracks i.val ε m) (b : Gauge a ε)

def pay (hf : UnitSlope f) (hg : UnitSlope g) (hm : 0 ≤ M) : Drop L :=
  ⟨t.top.shift b hf hm,t.bottom.shift b hg hm⟩

/-- Select the fast backward segment on top, and its complement on
the bottom. The zero selector is useful for the coarse bound. -/
def primary (hf : UnitSlope f) : Drop L :=
  t.pay b hf hf.neg b.height_pos.le

private theorem primary_margin (hf : UnitSlope f) (p q : ℝ)
    (hp : 9*b.reach ≤ depth L p) (hq : 9*b.reach ≤ depth L q)
    (hd : |p-q| ≤ 2*b.reach) :
    b.height ≤ (t.primary b hf).top.val (t.top.coord p) +
      (t.primary b hf).bottom.val (t.bottom.coord q) := by
  have he := hf p q
  obtain h | h := le_total (f p) 0
  · have hm : (t.primary b hf).top.val (t.top.coord p) = b.height := by
      change gate _ _ (window _ _ f (t.top.coord.symm (t.top.coord p))) = _
      rw [OrderIso.symm_apply_apply]
      exact window_full b.positive hp (by linarith only [h,b.positive])
    rw [hm]
    exact le_add_of_nonneg_right ((t.primary b hf).bottom.nonneg _)
  · have hm : (t.primary b hf).bottom.val (t.bottom.coord q) = b.height := by
      change gate _ _ (window _ _ (-f) (t.bottom.coord.symm (t.bottom.coord q))) = _
      rw [OrderIso.symm_apply_apply]
      apply window_full b.positive hq
      rw [Pi.neg_apply]
      linarith only [h,b.positive,(abs_le.mp he).2,hd]
    rw [hm]
    exact le_add_of_nonneg_left ((t.primary b hf).top.nonneg _)

private theorem neighbor (b : Gauge a ε) {p q : ℝ}
    (hp : 7*b.next.reach ≤ depth L p) (hd : |p-q| ≤ b.next.reach) :
    9*b.reach ≤ depth L p ∧ 9*b.reach ≤ depth L q := by
  simp only [Gauge.next] at hp hd
  exact ⟨by linarith only [hp,b.positive],
    by linarith only [hp,hd,b.positive,depth_sub L p q]⟩

private theorem lip_next {v : ℝ → ℝ} (e : Track a L ε m v) {f : ℝ → ℝ}
    (hf : UnitSlope f) (y z : ℝ) :
    |(e.shift b hf b.height_pos.le).val y-(e.shift b hf b.height_pos.le).val z| ≤
      b.next.height/b.next.width*|y-z| := by
  refine (e.band_lip b hf b.height_pos.le y z).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  change b.height/b.width ≤ 4*b.height/(2*b.width)
  rw [div_le_div_iff₀ b.width_pos (mul_pos two_pos b.width_pos)]
  linarith only [mul_pos b.height_pos b.width_pos]

theorem upper_room (hf : UnitSlope f) (hx : 8*b.next.reach ≤ depth L (t.top.coord.symm x)) :
    Room ((t.primary b hf).move i).val 128 b.next.width b.next.height x := by
  refine t.next_room b.next.width_pos b.next.narrow b.next.units b.next.ratio b.next.high hx
    ((t.primary b hf).le i) ?_ ?_
  · intro y z
    rw [← Pi.sub_apply,← Pi.sub_apply i.val.g,Drop.upper_diff]
    exact lip_next b t.top hf y z
  intro p q hp hd
  obtain ⟨ha,hb⟩ := neighbor b hp hd
  rw [← Pi.sub_apply,← Pi.sub_apply ((t.primary b hf).move i).val.k,
    Drop.upper_diff,Drop.lower_diff]
  simpa only [Gauge.next,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)] using
    t.primary_margin b hf p q ha hb hd

theorem lower_room (hf : UnitSlope f) (hx : 8*b.next.reach ≤ depth L (t.bottom.coord.symm x)) :
    Room ((t.primary b hf).move i).val.swap 128 b.next.width b.next.height x := by
  have hj := (t.primary b hf).le i
  have hj' : ((t.primary b hf).move i).val.swap ≤ i.val.swap :=
    ⟨fun y => sub_le_sub le_rfl (hj.2 y),fun y => sub_le_sub le_rfl (hj.1 y)⟩
  refine t.swap.next_room b.next.width_pos b.next.narrow b.next.units b.next.ratio b.next.high hx
    hj' ?_ ?_
  · intro y z
    rw [← Pi.sub_apply,← Pi.sub_apply i.val.swap.g,Drop.swapped_diff]
    exact lip_next b t.bottom hf.neg y z
  intro p q hp hd
  obtain ⟨ha,hb⟩ := neighbor b hp hd
  have he := t.primary_margin b hf q p hb ha (by rw [abs_sub_comm]; exact hd)
  change b.next.height/4 ≤ (i.val.swap.g (t.bottom.coord p) -
    ((t.primary b hf).move i).val.swap.g (t.bottom.coord p)) +
    ((a-((t.primary b hf).move i).val.g (t.top.coord q)) - (a-i.val.g (t.top.coord q)))
  rw [← Pi.sub_apply,Drop.swapped_diff,sub_sub_sub_cancel_left,← Pi.sub_apply i.val.g,
    Drop.upper_diff,add_comm]
  simpa only [Gauge.next,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)] using he

end Tracks

end UniqueCFT.Geometry.Pulse.Short
end

module

public import UniqueCFT.Entropy.Loop.Fillet.Vertical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Three formulas for the height.  The closed domains deliberately
overlap at the two tangencies. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set Real

def arcHeight (s u β x : ℝ) :=
  depth s u β - s + √(s^2 - coord s u β x ^ 2)

def fixedHeight (u x : ℝ) :=
  if x ≤ 0 then drop u (-x) else 0

variable {s u β x θ : ℝ}

theorem arc_sqrt (hs : 0 < s) (hc : 0 ≤ cos θ) :
    √(s^2 - (s*sin θ)^2) = s*cos θ := by
  have he : s^2 - (s*sin θ)^2 = (s*cos θ)^2 := by
    linarith only [congrArg (fun t => s^2*t) (sin_sq_add_cos_sq θ)]
  rw [he,sqrt_sq (mul_nonneg hs.le hc)]

theorem drop_sin (hs : 0 < s) (hc : 0 ≤ cos θ) :
    drop s (s*sin θ) = s * (1-cos θ) := by
  rw [drop,arc_sqrt hs hc]
  ring

theorem height_left (hx : x ≤ -((s+u)*sin β)) : height s u β x = depth s u β := by
  rw [height,level,ite_eq_left (by linarith only [hx] : x+(s+u)*sin β ≤ 0),neg_zero,zero_add]

theorem height_middle (hs : 0 < s) (hx : coord s u β x ∈ Icc 0 (s*sin β)) :
    height s u β x = arcHeight s u β x := by
  rw [height,level,arcHeight]
  change - (if coord s u β x ≤ 0 then _ else _) + _ = _
  split
  · rename_i hh
    rw [le_antisymm hh hx.1,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,sqrt_sq hs.le]
    ring
  unfold coord at hx
  rw [ite_eq_left hx.2,drop,coord]
  ring

theorem height_right (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Icc 0 (π/2))
    (hx : -(u*sin β) ≤ x) : height s u β x = fixedHeight u x := by
  have hh : s*sin β ≤ coord s u β x := by unfold coord; linarith only [hx]
  have hp := sin_nonneg_of_nonneg_of_le_pi hb.1 (hb.2.trans (half_le_self pi_pos.le))
  have hc := cos_nonneg_of_mem_Icc
    (show β ∈ Icc (-(π/2)) (π/2) from ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans hb.1,hb.2⟩)
  rcases hh.eq_or_lt with h|h
  · have he : -x = u*sin β := by unfold coord at h; linarith only [h]
    have hz : x ≤ 0 := by linarith only [he,mul_nonneg hu.le hp]
    rw [height_middle hs ⟨(mul_nonneg hs.le hp).trans_eq h,h.ge⟩,
      arcHeight,← h,arc_sqrt hs hc,fixedHeight,ite_eq_left hz,he,drop_sin hu hc,depth]
    ring
  have h₁ := (mul_nonneg hs.le hp).trans_lt h
  unfold coord at h h₁
  rw [height,level,ite_eq_right h₁.not_ge,ite_eq_right h.not_ge,fixedHeight]
  simp only [add_le_iff_nonpos_left,show (s+u)*sin β-(x+(s+u)*sin β) = -x by ring]
  split <;> ring

theorem height_arc (hs : 0 < s) (hb : β ∈ Icc 0 (1/2)) (ht : θ ∈ Icc 0 β) (u : ℝ) :
    height s u β (s*sin θ - (s+u)*sin β) = depth s u β - s*(1-cos θ) := by
  have hx : coord s u β (s*sin θ - (s+u)*sin β) ∈ Icc 0 (s*sin β) := by
    rw [coord,sub_add_cancel]
    exact ⟨mul_nonneg hs.le (angle_sin ⟨ht.1,ht.2.trans hb.2⟩),
      mul_le_mul_of_nonneg_left (sin_le_sin_of_le_of_le_pi_div_two
        ((neg_nonpos.mpr pi_div_two_pos.le).trans ht.1) (angle_small hb) ht.2) hs.le⟩
  have hc : 0 ≤ cos θ :=
    (by norm_num : (0:ℝ) ≤ 1/2).trans (cos_lower ⟨ht.1,ht.2.trans hb.2⟩)
  rw [height_middle hs hx,arcHeight,coord,sub_add_cancel,arc_sqrt hs hc]
  ring

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end

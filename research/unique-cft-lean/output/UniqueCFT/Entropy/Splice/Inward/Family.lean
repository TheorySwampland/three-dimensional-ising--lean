module

public import UniqueCFT.Entropy.Splice.Inward.Track
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The physical disk and apron stay fixed as the transverse radius
moves. The distant observation cutoff is allowed to increase slightly
to accommodate the common change of frame. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

variable (p : Track)

theorem outer_pos : 0 < p.L := (mul_pos (by norm_num) p.rad).trans_le p.outer

theorem outer_adjust (x : ℝ) (hx : 0 < x) : p.L ≤ p.L*(1+x/p.r) :=
  le_mul_of_one_le_right p.outer_pos.le (le_add_of_nonneg_right (div_pos hx p.rad).le)

def adjust (x : ℝ) (hx : 0 < x) (hu : x ≤ p.ρ) : Track where
  r := p.r
  b := p.b
  s := p.s
  d := p.d
  L := p.L*(1+x/p.r)
  ρ := x
  δ := min (x/64) (x^2/(32*p.r))
  rad := p.rad
  pos := p.pos
  upper := p.upper
  narrow := p.narrow
  depth := p.depth
  local_width := p.local_width
  outer := p.outer.trans (p.outer_adjust x hx)
  gap := lt_min (div_pos hx (by norm_num))
    (div_pos (pow_pos hx _) (mul_pos (by norm_num) p.rad))
  thin := by linarith only [min_le_left (x/64) (x^2/(32*p.r))]
  tiny := (mul_le_mul_of_nonneg_left hu (by norm_num)).trans p.tiny
  margin := by
    rw [mul_comm,← le_div_iff₀ (mul_pos (show (0:ℝ) < 32 by norm_num) p.rad)]
    exact min_le_right _ _

theorem adjust_strict : StrictMono (fun x : ℝ => p.L*(1+x/p.r)) :=
  fun _ _ h => mul_lt_mul_of_pos_left
    (add_lt_add_right (div_lt_div_of_pos_right h p.rad) _) p.outer_pos

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end

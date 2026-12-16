module

public import UniqueCFT.Geometry.Pulse.Short.Clear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The scale of a short-edge payment. Width is measured in physical
coordinates, while reach is measured in the common path parameter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short

structure Gauge (a ε : ℝ) where
  height : ℝ
  width : ℝ
  reach : ℝ
  diameter : 0 < a
  fraction : 0 < ε
  slow : ε ≤ 1
  high : a ≤ height
  positive : 0 < reach
  ratio : width = ε*reach
  units : width^2 = a*ε*height

namespace Gauge

variable {a ε : ℝ} (b : Gauge a ε)

theorem height_pos : 0 < b.height := b.diameter.trans_le b.high
theorem width_pos : 0 < b.width := b.ratio.symm ▸ mul_pos b.fraction b.positive

theorem narrow : b.width ≤ b.height := by
  have h : b.width^2 ≤ b.height^2 := by
    rw [b.units,sq b.height]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right b.diameter.le b.slow).trans b.high) b.height_pos.le
  exact le_of_sq_le_sq h b.height_pos.le

theorem eq_height : ε*b.reach^2 = a*b.height := by
  have h := b.units
  rw [b.ratio] at h
  apply mul_left_cancel₀ b.fraction.ne'
  linarith only [h]

theorem reaches : a ≤ b.reach := by
  have hh : a^2 ≤ b.reach^2 := by
    rw [sq a]
    exact (mul_le_mul_of_nonneg_left b.high b.diameter.le).trans
      (b.eq_height.symm.le.trans (mul_le_of_le_one_left (sq_nonneg _) b.slow))
  exact le_of_sq_le_sq hh b.positive.le

def next : Gauge a ε where
  height := 4*b.height
  width := 2*b.width
  reach := 2*b.reach
  diameter := b.diameter
  fraction := b.fraction
  slow := b.slow
  high := by linarith only [b.high,b.height_pos]
  positive := mul_pos two_pos b.positive
  ratio := by rw [b.ratio];ring
  units := by rw [mul_pow,b.units];ring

end Gauge

/-- The integer index n fixes the speed margin. -/
def fraction (n : ℕ) : ℝ := (1/(2:ℝ)^n)^2

theorem fraction_pos (n : ℕ) : 0 < fraction n := by unfold fraction; positivity

theorem fraction_le (n : ℕ) : fraction n ≤ 1 := by
  unfold fraction
  exact pow_le_one₀ (by positivity) (one_div_le_one_div_of_le zero_lt_one
    (one_le_pow₀ (by norm_num)) |>.trans_eq (one_div_one))

variable {a : ℝ}

def gauge (ha : 0 < a) (n j : ℕ) : Gauge a (fraction n) where
  height := a*4^j
  width := a/2^n*2^j
  reach := a*2^n*2^j
  diameter := ha
  fraction := fraction_pos n
  slow := fraction_le n
  high := le_mul_of_one_le_right ha.le (one_le_pow₀ (by norm_num))
  positive := by positivity
  ratio := by unfold fraction; field_simp
  units := by
    unfold fraction
    have h4 : (2^j : ℝ)^2 = 4^j := by rw [← pow_mul,mul_comm j 2,pow_mul]; norm_num
    rw [mul_pow,h4,div_pow,div_pow]
    ring

theorem gauge_succ (ha : 0 < a) (n j : ℕ) : gauge ha n (j+1) = (gauge ha n j).next := by
  simp only [gauge,Gauge.next,pow_succ]
  congr 1 <;> ring

end UniqueCFT.Geometry.Pulse.Short
end

module

public import UniqueCFT.Geometry.Polygon.Shape
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The fixed label interval makes the side length comparable to the
front length. All estimates include the original rounding radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Polygon

open Set Real Metric
open scoped Topology

/-- Side length of the polygon before adding the rounding disk. -/
def side (n : ℕ) (q r : ℝ) := 2 * tan (turn n / 2) * (q-r)

/-- Inradius after rounding. The label c fixes a fraction of n v. -/
def radius (n : ℕ) (v c r : ℝ) := (n:ℝ) * v * c * r

variable {n : ℕ} {v c r : ℝ}

theorem turn_half (hn : 2 ≤ n) :
    0 < turn n ∧ turn n ≤ π/2 := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨div_pos pi_pos (two_pos.trans_le h), div_le_div_of_nonneg_left pi_pos.le two_pos h⟩

theorem tan_bounds (hn : 2 ≤ n) :
    turn n / 2 ≤ tan (turn n / 2) ∧ tan (turn n / 2) ≤ turn n := by
  obtain ⟨hp,hu⟩ := turn_half hn
  refine ⟨le_tan (half_pos hp).le (by linarith only [hu, pi_pos]), ?_⟩
  have hc : 1/2 ≤ cos (turn n / 2) := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi (half_pos hp).le (by linarith [pi_pos])
      (by linarith only [hu,pi_pos])
  rw [tan_eq_sin_div_cos, div_le_iff₀ ((by norm_num : (0:ℝ) < 1/2).trans_le hc)]
  exact (sin_le (half_pos hp).le).trans_eq (show turn n/2 = turn n*(1/2) by ring) |>.trans
    (mul_le_mul_of_nonneg_left hc hp.le)

theorem scale_large (hn : 256 ≤ n) (hv : 0 < v) (hl : v ^ (-(8:ℝ)) ≤ (n:ℝ)) :
    128 ≤ (n:ℝ) * v := by
  have hn' : (256:ℝ) ≤ n := by exact_mod_cast hn
  have hp := (by norm_num : (0:ℝ) < 256).trans_le hn'
  have hu := rpow_le_rpow_of_nonpos (rpow_pos_of_pos hv _) hl
    (by norm_num : -(1/8:ℝ) ≤ 0)
  rw [← rpow_mul hv.le, show -(8:ℝ) * -(1/8) = 1 by norm_num, rpow_one] at hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu hp.le)
  have he : (n:ℝ) * (n:ℝ) ^ (-(1/8:ℝ)) = (n:ℝ) ^ (7/8:ℝ) := by
    simpa only [rpow_one, show (1:ℝ) + -(1/8) = 7/8 by norm_num] using
      (rpow_add hp 1 (-(1/8:ℝ))).symm
  rw [he]
  refine le_trans ?_ (rpow_le_rpow (by norm_num : (0:ℝ) ≤ 256) hn' (by norm_num : (0:ℝ) ≤ 7/8))
  have h₈ : (256:ℝ) = (2:ℝ) ^ (8:ℝ) := by norm_num
  rw [h₈, ← rpow_mul zero_le_two, show (8:ℝ)*(7/8)=7 by norm_num]
  norm_num

theorem radius_lower (hn : 256 ≤ n) (hv : 0 < v) (hl : v ^ (-(8:ℝ)) ≤ (n:ℝ))
    (hc : c ∈ Icc (1/16:ℝ) (1/12)) (hr : 0 < r) : 8*r ≤ radius n v c r := by
  refine mul_le_mul_of_nonneg_right ?_ hr.le
  have ht := scale_large hn hv hl
  have hh := mul_le_mul ht hc.1 (by norm_num : (0:ℝ) ≤ 1/16)
    ((by norm_num : (0:ℝ) ≤ 128).trans ht)
  norm_num at hh
  exact hh

theorem side_bounds (hn : 256 ≤ n) (hv : 0 < v) (hl : v ^ (-(8:ℝ)) ≤ (n:ℝ))
    (hc : c ∈ Icc (1/16:ℝ) (1/12)) (hr : 0 < r) :
    v*r/16 ≤ side n (radius n v c r) r ∧ side n (radius n v c r) r ≤ v*r := by
  have hn' : 2 ≤ n := by omega
  have hp := (turn_half hn').1
  have he : turn n * radius n v c r = (π*c) * (v*r) := by
    have hN : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
    unfold turn radius
    field_simp
  have hR := radius_lower hn hv hl hc hr
  have hq : 0 ≤ radius n v c r := by linarith only [hR,hr]
  have hq' : 0 ≤ radius n v c r - r := by linarith only [hR,hr]
  obtain ⟨ht,ht'⟩ := tan_bounds hn'
  have hC : 0 ≤ c := (by norm_num : (0:ℝ) ≤ 1/16).trans hc.1
  unfold side
  constructor
  · have h₁ := mul_le_mul (show turn n ≤ 2*tan (turn n/2) by linarith only [ht])
      (show radius n v c r / 2 ≤ radius n v c r - r by linarith only [hR,hr])
      (div_nonneg hq zero_le_two) (by linarith only [ht,hp])
    have h₂ := mul_le_mul_of_nonneg_right
      (mul_le_mul pi_gt_three.le hc.1 (by norm_num : (0:ℝ) ≤ 1/16) pi_pos.le)
      (mul_pos hv hr).le
    linarith only [h₁,h₂,he,mul_pos hv hr]
  · have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left ht' zero_le_two)
      (sub_le_self (radius n v c r) hr.le) hq' (mul_nonneg zero_le_two hp.le)
    have h₂ := mul_le_mul_of_nonneg_right
      (mul_le_mul pi_lt_four.le hc.2 hC (by norm_num : (0:ℝ) ≤ 4))
      (mul_pos hv hr).le
    linarith only [h₁,h₂,he,mul_pos hv hr]

end UniqueCFT.Geometry.Polygon
end

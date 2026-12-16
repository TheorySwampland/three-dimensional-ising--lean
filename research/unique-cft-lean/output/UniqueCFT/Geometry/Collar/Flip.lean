module

public import UniqueCFT.Geometry.Collar.Open
public import UniqueCFT.Geometry.Collar.Disk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spherical inversion with a horizontal displacement. A prescribed
pair of guard arcs determines the displacement. The disk exterior
moves to the unit disk, and the two intervening arcs have opposite
horizontal coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Complex Set Metric

def flip (r c : ℝ) (z : ℂ) : ℂ := ((r : ℂ) - c*z)/(z - c*r)

def lateral (r c : ℝ) (z : ℂ) : ℝ := (1+c^2)*r*z.re - c*(r^2+‖z‖^2)

theorem flip_re (r c : ℝ) (z : ℂ) :
    (flip r c z).re = lateral r c z / normSq (z-c*r) := by
  rw [flip,div_re,← add_div]
  congr 1
  simp [lateral,← normSq_eq_norm_sq,normSq_apply]
  ring

theorem flip_height {r c : ℝ} {z : ℂ} (hd : z-c*r ≠ 0) :
    Chart.height 1 (flip r c z) = (1-c^2)*(r^2-‖z‖^2) / normSq (z-c*r) := by
  rw [Chart.height,flip,normSq_div,one_pow,div_sub_one (normSq_pos.mpr hd).ne']
  congr 1
  simp [← normSq_eq_norm_sq,normSq_apply]
  ring

theorem lateral_eq {r c t : ℝ} {z : ℂ} (he : (1+c^2)*t = 2*c) (hz : 0 < ‖z‖) :
    lateral r c z = (1+c^2)*r*‖z‖*(dir z-t) - c*(r-‖z‖)^2 := by
  rw [mul_sub,dir, mul_assoc, mul_div_cancel₀ _ hz.ne']
  unfold lateral
  linarith only [congrArg (fun x => x*r*‖z‖) he]

variable {s r t η c : ℝ} {z : ℂ}

theorem flip_regular (hr : 0 < r) (hc : c ∈ Ioo (0:ℝ) 1) (hz : r ≤ ‖z‖) :
    z - c*r ≠ 0 := by
  intro he
  rw [sub_eq_zero.mp he,norm_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hc.1,abs_of_pos hr] at hz
  exact hz.not_gt (mul_lt_of_lt_one_left hr hc.2)

theorem flip_disk (hr : 0 < r) (hc : c ∈ Ioo (0:ℝ) 1) (hz : r < ‖z‖) :
    flip r c z ∈ ball (0 : ℂ) 1 := by
  have hd := flip_regular hr hc hz.le
  rw [Chart.mem_ball_iff one_pos,flip_height hd]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
    (sub_pos.mpr (by simpa using (sq_lt_sq₀ hc.1.le zero_le_one).mpr hc.2))
    (sub_neg.mpr ((sq_lt_sq₀ hr.le (norm_nonneg _)).mpr hz))) (normSq_pos.mpr hd)

/-- A small relative thickness, with constants independent of the
absolute radius and the lattice scale. -/
structure Thin (s r t η c : ℝ) : Prop extends Valid s r t η where
  shift : c ∈ Ioo (0:ℝ) 1
  center : (1+c^2)*t = 2*c
  margin : c*r < s
  small : 4096*(r-s) ≤ η^2*r

namespace Thin

variable (h : Thin s r t η c)
include h

theorem width_lt : η < 1 := by linarith only [h.low,h.high]

theorem thick_le : 8*(r-s) < η*r := by
  have hs : η^2 * r < η*r := mul_lt_mul_of_pos_right
    (by nlinarith only [h.width, h.width_lt]) h.pos
  linarith only [h.small,h.thick,hs]

theorem twice : r < 2*s := by
  linarith only [h.thick_le,mul_lt_of_lt_one_left h.pos h.width_lt,h.pos]

theorem shell_regular (hz : z ∈ shell s r) : z-c*r ≠ 0 := by
  intro he
  have hs := (mem_shell.mp hz).2
  rw [sub_eq_zero.mp he,norm_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos h.shift.1,abs_of_pos h.pos] at hs
  exact h.margin.not_ge hs

theorem denominator (hz : z ∈ shell s r) : normSq (z-c*r) < 4*r^2 := by
  have hu : ‖z - c*r‖ < 2*r := by
    have he := norm_sub_le z ((c:ℂ)*r)
    rw [norm_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos h.shift.1,
      abs_of_pos h.pos] at he
    linarith only [he,h.margin,h.thick,(mem_shell.mp hz).1]
  rw [normSq_eq_norm_sq, show 4*r^2 = (2*r)^2 by ring]
  exact (sq_lt_sq₀ (norm_nonneg _) (by linarith only [h.pos])).mpr hu

end Thin
end UniqueCFT.Geometry.Collar.Band
end

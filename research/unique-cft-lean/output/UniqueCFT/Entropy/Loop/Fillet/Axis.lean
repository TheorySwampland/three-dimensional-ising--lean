module

public import UniqueCFT.Entropy.Loop.Fillet.Parallel
public import UniqueCFT.Entropy.Loop.ForceSupport
public import UniqueCFT.Entropy.Repair.Shoulder
public import UniqueCFT.Entropy.Repair.Motion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rotate the two shoulders until the continuing rays are horizontal.
The final translation fixes the right ray and its point of tangency. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set Real Geometry

def shift (u β : ℝ) := Complex.mk (-u*sin β) (u*(1-cos β))

def move (u β : ℝ) (z : ℂ) := rotation (Circle.exp (-β)) z + shift u β

def across (β : ℝ) (z : ℂ) := cos β*z.re + sin β*z.im

def upward (β : ℝ) (z : ℂ) := cos β*z.im - sin β*z.re

theorem move_re (u β : ℝ) (z : ℂ) :
    (move u β z).re = across β z - u*sin β := by
  rw [move,rotation_apply,Circle.coe_exp,Complex.exp_mul_I,
    ← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [shift,across,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,cos_neg,sin_neg]
  ring

theorem move_im (u β : ℝ) (z : ℂ) :
    (move u β z).im = upward β z + rise u β := by
  rw [move,rotation_apply,Circle.coe_exp,Complex.exp_mul_I,
    ← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [shift,upward,rise,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,cos_neg,sin_neg]
  ring

theorem inverse_re (β : ℝ) (z : ℂ) :
    cos β * across β z - sin β * upward β z = z.re := by
  unfold across upward
  linarith only [congrArg (fun x => x*z.re) (sin_sq_add_cos_sq β)]

theorem inverse_im (β : ℝ) (z : ℂ) :
    sin β * across β z + cos β * upward β z = z.im := by
  unfold across upward
  linarith only [congrArg (fun x => x*z.im) (sin_sq_add_cos_sq β)]

variable {β s u θ : ℝ}

theorem axis_angle_small (hb : β ∈ Ioc 0 (1/2:ℝ)) : β < π/2 := by
  linarith only [hb.2,pi_gt_three]

theorem axis_angle_pi (hb : β ∈ Ioc 0 (1/2:ℝ)) : β < π := by
  linarith only [hb.2,pi_gt_three]

theorem axis_angle_cos (hb : β ∈ Ioc 0 (1/2:ℝ)) : 0 < cos β :=
  cos_pos_of_mem_Ioo ⟨by linarith only [hb.1,pi_pos],axis_angle_small hb⟩

theorem axis_angle_sin (hb : β ∈ Ioc 0 (1/2:ℝ)) : 0 < sin β :=
  sin_pos_of_pos_of_lt_pi hb.1 (axis_angle_pi hb)

theorem move_arc (hs : 0 < s) (hb : β ∈ Ioc 0 (1/2:ℝ)) (ht : θ ∈ Icc 0 β) (u : ℝ) :
    move u β (-point s β (rise s θ)) =
      Complex.mk (s*sin (β-θ)-(s+u)*sin β) (depth s u β - rise s (β-θ)) := by
  rw [point_rise hs.le (axis_angle_pi hb) ht]
  apply Complex.ext
  · rw [move_re]
    simp only [across,Complex.neg_re,Complex.neg_im,asComplex,rise,sin_sub]
    ring
  · rw [move_im]
    simp only [upward,Complex.neg_re,Complex.neg_im,asComplex,rise,depth,cos_sub]
    ring

theorem move_arc_right (hu : 0 < u) (hb : β ∈ Ioc 0 (1/2:ℝ)) (ht : θ ∈ Icc 0 β) :
    move u β (point u β (rise u θ)) =
      Complex.mk (-u*sin (β-θ)) (rise u (β-θ)) := by
  rw [point_rise hu.le (axis_angle_pi hb) ht]
  apply Complex.ext
  · rw [move_re]
    simp only [across,asComplex,rise,sin_sub]
    ring
  · rw [move_im]
    simp only [upward,asComplex,rise,cos_sub]
    ring

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end

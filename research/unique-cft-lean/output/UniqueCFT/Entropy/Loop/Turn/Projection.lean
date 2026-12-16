module

public import UniqueCFT.Entropy.Loop.Turn.Vertex
public import UniqueCFT.Entropy.Loop.Fillet.TangentRay
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The horizontal projection of the arm follows the circular abscissa
up to tangency and is affine beyond it. A lower bound on the turning
angle confines all labels up to half the scale to a fixed window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Turn

open Real Set

variable {s t β φ R y : ℝ}

def projectSlope (t β : ℝ) := cos (t+β) / sin β

def projectRay (s t β y : ℝ) := joinX s t β + projectSlope t β * (y-rise s β)

theorem AtAngle.fillet (h : AtAngle s t β) : β ∈ Ioc 0 (1/2) :=
  ⟨h.beta.1,by linarith only [h.2.1,h.2.2.2]⟩

theorem AtAngle.rise_half (h : AtAngle s t β) (hs : s ≤ R) : rise s β ≤ R/2 := by
  have hk := Fillet.cos_lower (Ioc_subset_Icc_self h.fillet)
  rw [rise]
  linarith only [hs,mul_le_mul_of_nonneg_left hk h.1.le]

theorem AtAngle.project_angle (h : AtAngle s t β) (hp : φ ∈ Icc 0 β) :
    t+φ ∈ Icc (-(π/2)) (π/2) :=
  ⟨by linarith only [h.2.1,hp.1,two_le_pi],by linarith only [hp.2,h.2.2.2,two_le_pi]⟩

theorem AtAngle.project_mono (h : AtAngle s t β) : StrictMonoOn (joinX s t) (Icc 0 β) :=
  fun _ ha _ hb hab => mul_lt_mul_of_pos_left (sub_lt_sub_right
    (strictMonoOn_sin (h.project_angle ha) (h.project_angle hb) (add_lt_add_right hab _)) _) h.1

theorem AtAngle.join_pos (h : AtAngle s t β) : 0 < joinX s t β := by
  have hk := h.project_mono (left_mem_Icc.mpr h.beta.1.le)
    (right_mem_Icc.mpr h.beta.1.le) h.beta.1
  simpa only [joinX,add_zero,sub_self,mul_zero] using hk

theorem AtAngle.join_upper (h : AtAngle s t β) : joinX s t β ≤ s := by
  have ht := Fillet.angle_sin (show t ∈ Icc 0 (1/2) from
    ⟨h.2.1,by linarith only [h.2.2.2,h.beta.1]⟩)
  exact mul_le_of_le_one_right h.1.le ((sub_le_self _ ht).trans (sin_le_one _))

theorem AtAngle.project_lower (h : AtAngle s t β) : 1/2 ≤ projectSlope t β := by
  have hc := Fillet.cos_lower (show t+β ∈ Icc 0 (1/2) from
    ⟨add_nonneg h.2.1 h.beta.1.le,by linarith only [h.2.2.2]⟩)
  rw [projectSlope,le_div_iff₀ (Fillet.axis_angle_sin h.fillet)]
  linarith only [hc,sin_le_one β]

theorem AtAngle.project_upper (h : AtAngle s t β) (hb : 1/8 ≤ β) :
    projectSlope t β ≤ 16 := by
  have hk : 1/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith only [pi_lt_four])
  have hm := mul_le_sin h.beta.1.le (Fillet.axis_angle_small h.fillet).le
  rw [projectSlope,div_le_iff₀ (Fillet.axis_angle_sin h.fillet)]
  linarith only [cos_le_one (t+β),hm,mul_le_mul_of_nonneg_right hk h.beta.1.le,hb]

private theorem arm_horizontal (s t β y : ℝ) :
    (arm s t β y).re = cos t * abscissa s β y - sin t * y := by
  simp [arm,point,rotation_apply,Circle.coe_exp,Complex.mul_re,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]

theorem arm_rise (h : AtAngle s t β) (hp : φ ∈ Icc 0 β) :
    (arm s t β (rise s φ)).re = joinX s t φ := by
  rw [arm_horizontal,abscissa_rise h.1.le h.beta.2 hp,joinX,sin_add,rise]
  ring

theorem arm_ray (h : AtAngle s t β) (hy : rise s β ≤ y) :
    (arm s t β y).re = projectRay s t β y := by
  rcases hy.eq_or_lt with he|he
  · rw [← he,arm_rise h (right_mem_Icc.mpr h.beta.1.le),projectRay,sub_self,mul_zero,add_zero]
  have hp := Fillet.axis_angle_sin h.fillet
  have hk := Fillet.abscissa_tail s h.fillet he
  rw [arm_horizontal,projectRay,projectSlope,joinX,cos_add,sin_add]
  field_simp
  rw [rise] at hk ⊢
  linarith only [congrArg (fun a => cos t*a) hk,
    congrArg (fun a => s*cos t*a) (sin_sq_add_cos_sq β)]

theorem arm_join_le (h : AtAngle s t β) (hy : rise s β ≤ y) :
    joinX s t β ≤ (arm s t β y).re := by
  rw [arm_ray h hy,projectRay]
  exact le_add_of_nonneg_right (mul_nonneg (by linarith only [h.project_lower])
    (sub_nonneg.mpr hy))

theorem arm_upper (h : AtAngle s t β) (hb : 1/8 ≤ β) (hs : s ≤ R)
    (hy : y ∈ Icc (rise s β) (R/2)) : (arm s t β y).re ≤ 32*R := by
  rw [arm_ray h hy.1,projectRay]
  have hk := mul_le_mul_of_nonneg_right (h.project_upper hb) (sub_nonneg.mpr hy.1)
  linarith only [hk,hy.2,h.join_upper,hs,h.1,rise_nonneg h.1.le β]

end UniqueCFT.Entropy.Sweep.Shoulder.Turn
end

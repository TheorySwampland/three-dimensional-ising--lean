module

public import UniqueCFT.Entropy.Loop.Corner.Middle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A moving root on either ray of the middle junction admits an
interior half disk whose radius is one quarter of its height from
the junction. This avoids a singular constant at either end angle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open Set MeasureTheory Real Filter TwoSided Inner.Polygon Metric
open scoped Topology

variable {s β T x : ℝ} {z w : ℂ} {S : Finset Site → ℝ} {M : ℝ}

def rayTurn (β : ℝ) (j : Bool) : Circle :=
  if j then Circle.exp β else Circle.exp (π/2)

theorem upper_point (hb : β ∈ Ioo 0 (π/2)) (x : ℝ) :
    rayPoint β true x = rotation (Circle.exp β) ((x / sin β : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [rayPoint,↓reduceIte,rotation_apply,Circle.coe_exp,Complex.mul_re,
      Complex.exp_ofReal_mul_I_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    rw [mul_comm]
  · simp only [rayPoint,↓reduceIte,rotation_apply,Circle.coe_exp,Complex.mul_im,
      Complex.exp_ofReal_mul_I_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,
      mul_div_cancel₀ _ (acute_sine hb).ne']

theorem shifted_re (hb : β ∈ Ioo 0 (π/2)) (hx : 0 < x)
    (hw : w ∈ Step.halfDisk (x*(1/4))) :
    0 < w.re + x/sin β := by
  have he := hw.1
  rw [mem_ball,dist_zero_right] at he
  have hu : x ≤ x/sin β := (le_div_iff₀ (acute_sine hb)).mpr
    (mul_le_of_le_one_right hx.le (sin_le_one _))
  linarith only [neg_le_abs w.re,(Complex.abs_re_le_norm w).trans_lt he,hx,hu]

theorem ray_above (hb : β ∈ Ioo 0 (π/2)) (hx : 0 < x) (j : Bool)
    (hw : w ∈ Step.halfDisk (x*(1/4))) :
    rotation (rayTurn β j) w + rayPoint β j x ∈ elbow β := by
  have hi : w.im < 0 := hw.2
  cases j
  · have he := hw.1
    rw [mem_ball,dist_zero_right] at he
    have hu : w.re - x < 0 := by linarith only [Complex.re_le_norm w,he,hx]
    simp only [rayTurn,Bool.false_eq_true,↓reduceIte,rayPoint,elbow,mem_ofPred_eq,
      rotation_apply,Circle.coe_exp,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,sin_pi_div_two,cos_pi_div_two,
      zero_mul,one_mul,zero_sub,zero_add,add_zero,← sub_eq_add_neg]
    exact ⟨neg_pos.mpr hi,(mul_neg_of_pos_of_neg (acute_cosine hb) hu).trans
      (mul_pos (acute_sine hb) (neg_pos.mpr hi))⟩
  · rw [upper_point hb,rayTurn,ite_eq_left rfl,← map_add,elbow_rotate]
    simp only [sharp,mem_ofPred_eq,Complex.add_im,Complex.ofReal_im,add_zero,Complex.add_re,
      Complex.ofReal_re,sin_pi_div_two_sub,cos_pi_div_two_sub]
    exact ⟨hi,(mul_neg_of_pos_of_neg (acute_sine hb) hi).trans
      (mul_pos (acute_cosine hb) (shifted_re hb hx hw))⟩

theorem ray_below (hb : β ∈ Ioo 0 (π/2)) (x : ℝ) (j : Bool)
    (hw : w ∈ Step.halfDisk (x*(1/4))) :
    rotation (-rayTurn β j) w + rayPoint β j x ∉ elbow β := by
  have hi : w.im < 0 := hw.2
  have he : rotation (-rayTurn β j) w = rotation (rayTurn β j) (-w) := by simp [rotation_apply]
  rw [he]
  cases j
  · intro h
    have hp := h.1
    simp only [rayTurn,Bool.false_eq_true,↓reduceIte,rayPoint,rotation_apply,Circle.coe_exp,
      Complex.add_re,Complex.mul_re,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
      sin_pi_div_two,cos_pi_div_two,zero_mul,one_mul,zero_sub,add_zero,Complex.neg_im,neg_neg] at hp
    exact hi.not_ge hp.le
  · rw [upper_point hb,rayTurn,ite_eq_left rfl,← map_add,elbow_rotate]
    intro h
    have hp := h.1
    rw [Complex.add_im,Complex.ofReal_im,add_zero,Complex.neg_im] at hp
    exact hi.not_ge (neg_lt_zero.mp hp).le

theorem middle_half (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) (hT : 8*s < T)
    (hx : x ∈ Ioo 0 (T/2)) (j : Bool) (hw : w ∈ Step.halfDisk (x*(1/4))) :
    rotation (rayTurn β j) w + rayPoint β j x ∈ middle s β T := by
  have hi : |(rotation (rayTurn β j) w).im| < x*(1/4) := by
    refine (Complex.abs_im_le_norm _).trans_lt ?_
    rw [LinearIsometryEquiv.norm_map,← dist_zero_right]
    exact mem_ball.mp hw.1
  obtain ⟨hl,hu⟩ := abs_lt.mp hi
  have hy : |(rayPoint β j x).im| = x := by
    cases j <;> simp [rayPoint,abs_of_pos hx.1]
  obtain ⟨ha,hb'⟩ := abs_le.mp hy.le
  refine elbow_middle hs hb (by linarith only [hs,hT]) ?_ ?_ (ray_above hb hx.1 j hw)
  · rw [Complex.add_im]
    linarith only [hl,ha,hx.1,hx.2]
  · rw [Complex.add_im]
    linarith only [hu,hb',hx.2,hT,hs]

theorem middle_bound (h : StripEntropy S M) (he : ExteriorDecay S) (hs : 0 ≤ s)
    (hb : β ∈ Ioo 0 (π/2)) (hT : 8*s < T) (hx : x ∈ Ioo 0 (T/2)) (j : Bool) :
    |reading S s β T (level j T x)| ≤ pressure S (Step.halfDisk (x*(1/4))) 0 := by
  have ht : 2*s < T := by linarith only [hT,hs]
  rw [reading_middle S hs hb ht hx.1 (by linarith only [hT,hs,hx.2])]
  refine lower_half_abs h.submod h.site he (measurable_middle _ _ _) (rayTurn β j)
    (fun _ => middle_half hs hb hT hx j) ?_
  exact fun _ hw hm => ray_below hb x j hw (middle_elbow hs hb ht hm)

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end

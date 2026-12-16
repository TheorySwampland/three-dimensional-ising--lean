module

public import UniqueCFT.Entropy.Loop.Turn.Range
public import UniqueCFT.Entropy.Loop.Turn.Grade
public import UniqueCFT.Entropy.Loop.TorqueDouble
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The double-ended panel uses the original shoulder as its baseline.
Only the part with nonnegative distance from the contact is active. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Turn

open Real Set MeasureTheory Panel

def along (z : ℂ) := -z.re

def down (z : ℂ) := -z.im

def base (R x : ℝ) := roof R 0 (max x 0)

def offset (R : ℝ) (z : ℂ) := down z - base R (along z)

def mark (x y : ℝ) := Complex.mk (-x) (-y)

variable {s u R δ t β x y : ℝ}

theorem along_measurable : Measurable along := Complex.measurable_re.neg

theorem down_measurable : Measurable down := Complex.measurable_im.neg

theorem along_mark (x y : ℝ) : along (mark x y) = x := neg_neg _

theorem down_mark (x y : ℝ) : down (mark x y) = y := neg_neg _

theorem mark_eq (z : ℂ) : mark (along z) (down z) = z := by
  simp only [mark,along,down,neg_neg]

theorem roof_measurable (R : ℝ) : Measurable (Function.uncurry (roof R)) := by
  have hi : Measurable incline := by unfold incline; fun_prop
  have hr : Measurable (radius R) := by unfold radius coeff; fun_prop
  change Measurable (fun z : ℝ × ℝ => graph (radius R z.1) z.1 (incline z.1) z.2)
  unfold graph
  have hj : Measurable (fun z : ℝ × ℝ => joinX (radius R z.1) z.1 (incline z.1)) := by
    unfold joinX
    fun_prop
  apply Measurable.ite (measurableSet_le measurable_snd hj)
  · unfold arc; fun_prop
  unfold line
  fun_prop

theorem roof_section (R t : ℝ) : Measurable (roof R t) :=
  (roof_measurable R).comp (measurable_const.prodMk measurable_id')

theorem base_measurable (R : ℝ) : Measurable (base R) :=
  (roof_section _ _).comp (measurable_id'.max measurable_const)

theorem base_eq (R : ℝ) (hx : 0 ≤ x) : base R x = roof R 0 x := by
  rw [base,max_eq_left hx]

theorem initial (hR : 0 < R) : AtAngle (radius R 0) 0 (incline 0) := by
  rw [radius,coeff_zero]
  unfold AtAngle incline
  exact ⟨mul_pos hR (by norm_num),le_rfl,by norm_num,by norm_num⟩

theorem base_lipschitz (hR : 0 < R) (x y : ℝ) :
    |base R x - base R y| ≤ |x-y| := by
  apply ((initial hR).graph_lipschitz (le_max_right x 0) (le_max_right y 0)).trans
  refine (half_le_self (abs_nonneg _)).trans ?_
  exact abs_max_sub_max_le_abs x y 0

theorem along_bound (z w : ℂ) : |along z - along w| ≤ ‖z-w‖ := by
  rw [along,along,neg_sub_neg,abs_sub_comm,←Complex.sub_re]
  exact Complex.abs_re_le_norm _

theorem offset_bound (hR : 0 < R) (z w : ℂ) : |offset R z - offset R w| ≤ 2*‖z-w‖ := by
  rw [offset,offset,sub_sub_sub_comm,two_mul]
  apply (abs_sub _ _).trans
  apply add_le_add _ ((base_lipschitz hR _ _).trans (along_bound z w))
  rw [down,down,neg_sub_neg,abs_sub_comm,←Complex.sub_im]
  exact Complex.abs_im_le_norm _

def panel (hR : 0 < R) : Chart 2 where
  x := along
  y := offset R
  mark x y := mark x (y + base R x)
  x_measurable := along_measurable
  y_measurable := down_measurable.sub ((base_measurable R).comp along_measurable)
  x_bound z w := (along_bound z w).trans
    (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))
  y_bound := offset_bound hR
  close z x y := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    have h₁ : (z - mark x (y + base R x)).re = -(along z - x) := by
      rw [Complex.sub_re,along,mark]; dsimp; ring
    have h₂ : (z - mark x (y + base R x)).im =
        -((offset R z - y) + (base R (along z) - base R x)) := by
      rw [Complex.sub_im,mark,offset,down]; dsimp; ring
    rw [h₁,h₂,abs_neg,abs_neg]
    linarith only [abs_add_le (offset R z - y) (base R (along z) - base R x),
      base_lipschitz hR (along z) x,abs_nonneg (offset R z-y)]
  constant := by norm_num

end UniqueCFT.Entropy.Sweep.Shoulder.Turn
end

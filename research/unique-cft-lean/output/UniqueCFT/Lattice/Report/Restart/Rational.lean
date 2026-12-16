module

public import UniqueCFT.Lattice.Report.Restart.Curve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The odd reading, the even calibration bit and a bounded
preprocessing of a general test vector all have controlled secants. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open QFTModel.Ising3D Response
open scoped Classical

variable {a : ℝ} {F : Sensor Bool}

private theorem curve_of_secant (u : ℝ → ℝ) (f : RealTest) (g : ℝ → ℝ → ℝ)
    (hu : ∀ x y, |u x - u y| ≤ |x-y|) (he : ∀ x y, u x - u y = (x-y)*g x y)
    (hg : ∀ x y z, |g x y - g z z| ≤ 2 * (|x-z|+|y-z|)) :
    Curve (fun X => u (X f)) {f} 8 := by
  refine ⟨by norm_num,?_,?_⟩
  · intro X Y
    apply (hu _ _).trans
    simp only [readSize,Finset.sum_singleton,sub_apply]
    exact le_mul_of_one_le_left (abs_nonneg _) (by norm_num)
  intro X Y
  refine ⟨Y f * g (X f) (X f),?_⟩
  intro s t hs ht
  simp only [readSize,Finset.sum_singleton,add_apply,smul_apply,smul_eq_mul]
  rw [he,add_sub_add_left_eq_sub,← sub_mul,mul_assoc,← mul_sub,← mul_sub,
    abs_mul,abs_mul]
  have hi := hg (X f+s*Y f) (X f+t*Y f) (X f)
  rw [add_sub_cancel_left,add_sub_cancel_left,abs_mul,abs_mul] at hi
  have hj : |g (X f+s*Y f) (X f+t*Y f)-g (X f) (X f)| ≤ 8*|Y f| :=
    hi.trans (by linarith only [mul_le_mul_of_nonneg_right hs (abs_nonneg (Y f)),
      mul_le_mul_of_nonneg_right ht (abs_nonneg (Y f))])
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj (abs_nonneg _))
    (abs_nonneg _)).trans_eq (by ring)

theorem profile_curve (f : RealTest) : Curve (fun X => profile (X f)) {f} 8 :=
  curve_of_secant profile f secant profile_change profile_secant fun x y z => secant_change x y z z

private theorem cross_change (x y z : ℝ) :
    |profile x * reciprocal y + reciprocal x * profile y -
      (profile z * reciprocal z + reciprocal z * profile z)| ≤ 2 * (|x-z| + |y-z|) := by
  have aux {u v w t : ℝ} (hv : |v| ≤ 1) (hw : |w| ≤ 1)
      (hu : |u-w| ≤ |x-z|) (ht : |v-t| ≤ |y-z|) :
      |u*v-w*t| ≤ |x-z|+|y-z| := by
    apply (abs_sub_le _ (w*v) _).trans
    rw [← sub_mul,← mul_sub,abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hv).trans hu)
      ((mul_le_of_le_one_left (abs_nonneg _) hw).trans ht)
  rw [add_sub_add_comm,two_mul]
  exact (abs_add_le _ _).trans (add_le_add
    (aux (reciprocal_bound _) ((profile_bound _).trans (by norm_num)) (profile_change _ _)
      (reciprocal_change _ _))
    (aux ((profile_bound _).trans (by norm_num)) (reciprocal_bound _) (reciprocal_change _ _)
      (profile_change _ _)))

theorem reciprocal_curve (f : RealTest) : Curve (fun X => reciprocal (X f)) {f} 8 := by
  refine curve_of_secant reciprocal f
    (fun x y => -(profile x * reciprocal y + reciprocal x * profile y)) reciprocal_change ?_ ?_
  · intro x y
    unfold reciprocal profile
    field_simp
    ring
  intro x y z
  rw [neg_sub_neg,abs_sub_comm]
  exact cross_change x y z

theorem even_tame (f : RealTest) : TameSensor (evenSensor f) := by
  intro b
  have he : (fun X => ((evenSensor f).read X).mass b) =
      fun X => 1/2 + (if b then -(1/4) else 1/4)*reciprocal (X f) := by
    funext X
    change (evenLaw (fun _ => X f)).mass b = _
    cases b <;> simp [evenLaw,gauge_eq] <;> ring
  rw [he]
  exact ⟨_,_,(reciprocal_curve f).affine_map _ _⟩

theorem odd_tame (f : RealTest) (h : ∀ X, (F.read X).mean score = profile (X f)) :
    TameSensor F := by
  intro b
  have he : (fun X => (F.read X).mass b) =
      fun X => 1/2 + (if b then 1/2 else -(1/2))*profile (X f) := by
    funext X
    have ht := (F.read X).total
    have hu := h X
    simp only [Law.mean,score,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,mul_one,
      mul_neg] at ht hu
    cases b <;> simp <;> linarith only [ht,hu]
  rw [he]
  exact ⟨_,_,(profile_curve f).affine_map _ _⟩

def trim (a x : ℝ) := x / (1+(a*x)^2)

theorem trim_eq (ha : 0 < a) (x : ℝ) : trim a x = a⁻¹ * profile (a*x) := by
  unfold trim profile
  field_simp

@[simp] theorem trim_neg (a x : ℝ) : trim a (-x) = -trim a x := by simp [trim,neg_div]

theorem trim_bound (ha : 0 < a) (x : ℝ) : |trim a x| ≤ a⁻¹ := by
  rw [trim_eq ha,abs_mul,abs_of_pos (inv_pos.mpr ha)]
  exact mul_le_of_le_one_right (by positivity) ((profile_bound _).trans (by norm_num))

theorem trim_change (ha : 0 < a) (x y : ℝ) : |trim a x - trim a y| ≤ |x-y| := by
  rw [trim_eq ha,trim_eq ha,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr ha)]
  apply (mul_le_mul_of_nonneg_left (profile_change _ _) (inv_pos.mpr ha).le).trans_eq
  rw [← mul_sub,abs_mul,abs_of_pos ha,inv_mul_cancel_left₀ ha.ne']

theorem trim_curve (ha : 0 < a) (f : RealTest) :
    ∃ (S : Finset RealTest) (C : ℝ), Curve (fun X => trim a (X f)) S C := by
  have he : (fun X : TemperedField => trim a (X f)) =
      fun X => 0 + a⁻¹ * profile (X (a • f)) := by
    funext X
    rw [zero_add,map_smul,smul_eq_mul,trim_eq ha]
  rw [he]
  exact ⟨_,_,(profile_curve _).affine_map _ _⟩

end UniqueCFT.Report.Restart
end

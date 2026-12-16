module

public import UniqueCFT.Analysis.Rigidity.Velocity.Switch
public import UniqueCFT.Analysis.Rigidity.Velocity.Clip
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! A displacement cap and a radial cutoff localize the update.
A correction by at most δ on an inner ball costs δ/r in the
one-sided bound, where r is the thickness of the transition region. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] {z x y u v : E} {R r δ L M m : ℝ}

def cutoff (z : E) (R r : ℝ) (x : E) : ℝ :=
  max (min ((R+r-‖x-z‖)/r) 1) 0

theorem cutoff_mem (z : E) (R r : ℝ) (x : E) :
    cutoff z R r x ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_right _ _,max_le (min_le_right _ _) zero_le_one⟩

theorem cutoff_one (hr : 0 < r) (hx : ‖x-z‖ ≤ R) : cutoff z R r x = 1 := by
  rw [cutoff,min_eq_right ((one_le_div hr).mpr (by linarith only [hx])),
    max_eq_left zero_le_one]

theorem cutoff_zero (hr : 0 < r) (hx : R+r ≤ ‖x-z‖) : cutoff z R r x = 0 := by
  rw [cutoff,max_eq_right ((min_le_left _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hr.le))]

theorem cutoff_width (hr : 0 < r) (hx : ‖x-z‖ ≤ R+r) :
    cutoff z R r x*r ≤ R+r-‖x-z‖ := by
  rw [← le_div_iff₀ hr,cutoff]
  exact max_le (min_le_left _ _) (div_nonneg (sub_nonneg.mpr hx) hr.le)

theorem cutoff_diff (z : E) (R : ℝ) (hr : 0 < r) (x y : E) :
    |cutoff z R r y-cutoff z R r x| ≤ ‖y-x‖/r := by
  unfold cutoff
  refine (abs_max_sub_max_le_abs _ _ _).trans
    ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_))
  · rw [← sub_div,sub_sub_sub_cancel_left,abs_div,abs_of_pos hr]
    exact div_le_div_of_nonneg_right ((abs_norm_sub_norm_le _ _).trans_eq
      (by rw [sub_sub_sub_cancel_right,norm_sub_rev])) hr.le
  rw [sub_self,abs_zero]
  exact div_nonneg (norm_nonneg _) hr.le

namespace Body

variable [InnerProductSpace ℝ E] (B : Body E)

def localize (M : ℝ) (z : E) (R r δ : ℝ) (x u : E) :=
  interpolate (cutoff z R r x) u (B.clipped M δ x u)

theorem localize_outside (hr : 0 < r) (hx : R+r ≤ ‖x-z‖) :
    B.localize M z R r δ x u = u := by rw [localize,cutoff_zero hr hx,interpolate_zero]

theorem localize_inside (hr : 0 < r) (hx : ‖x-z‖ ≤ R)
    (hu : ‖B.adjust M x u-u‖ ≤ δ) :
    B.localize M z R r δ x u = B.adjust M x u := by
  rw [localize,cutoff_one hr hx,interpolate_one,B.clipped_eq hu]

theorem localize_bound (M : ℝ) (z : E) (R r : ℝ) (hδ : 0 ≤ δ) (x u : E) :
    ‖B.localize M z R r δ x u-u‖ ≤ cutoff z R r x*δ := by
  have h := (cutoff_mem z R r x).1
  rw [show B.localize M z R r δ x u-u = cutoff z R r x • (B.clipped M δ x u-u) by
    unfold localize interpolate
    module,norm_smul_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (B.clipped_control hδ _ _ _) h

theorem localize_increment (h : Increment L m x y u v) (hl : L ≤ M)
    (z : E) (R : ℝ) (hr : 0 < r) (hδ : 0 ≤ δ) :
    Increment M (m-δ/r) x y (B.localize M z R r δ x u) (B.localize M z R r δ y v) := by
  apply (h.raise hl).switch (B.clipped_increment h hl hδ) (cutoff_mem _ _ _ _)
  exact (mul_le_mul (cutoff_diff z R hr x y) (B.clipped_control hδ _ _ _)
    (norm_nonneg _) (div_nonneg (norm_nonneg _) hr.le)).trans_eq (by ring)

end Body
end UniqueCFT.Rigidity.Velocity
end

module

public import UniqueCFT.Analysis.Rigidity.Velocity.LogCoordinate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalize the logarithmic trial velocity separately at each
vertex. A change of weight costs at most twice the chord length in
the numerator, even if one vertex is much closer to the origin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.LogBound

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v x y : E} {C : ℝ}

def frequency (x : E) := -Real.log ‖x‖

def normalize (x u : E) := (frequency x)⁻¹ • u

omit [InnerProductSpace ℝ E] in
theorem frequency_large (hx : ‖x‖ ≤ Real.exp (-(2*(C+3)))) (hx' : x ≠ 0) :
    2*(C+3) ≤ frequency x := by
  have h := Real.log_le_log (norm_pos_iff.mpr hx') hx
  rw [Real.log_exp] at h
  exact le_neg.mpr (by linarith only [h])

theorem node (hC : 0 ≤ C) (hx : ‖x‖ ≤ Real.exp (-(2*(C+3))))
    (hu : ‖u-frequency x • x‖ ≤ C*‖x‖) :
    ‖normalize x u‖ ≤ 2*‖x‖ ∧ ‖x‖^2/2 ≤ ⟪x,normalize x u⟫ := by
  by_cases he : x = 0
  · subst x
    simp [normalize,frequency]
  have hr := frequency_large hx he
  have hs : 0 < frequency x := by linarith only [hC,hr]
  have hp := mul_le_mul_of_nonneg_right (show 2*C ≤ frequency x by linarith only [hr])
    (norm_nonneg x)
  have hn := (norm_sub_norm_le u (frequency x • x)).trans hu
  rw [norm_smul_of_nonneg hs.le] at hn
  have hd := (abs_real_inner_le_norm x (u-frequency x • x)).trans
    (mul_le_mul_of_nonneg_left hu (norm_nonneg x))
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at hd
  unfold normalize
  rw [norm_smul_of_nonneg (inv_nonneg.mpr hs.le),real_inner_smul_right,
    inv_mul_le_iff₀ hs,le_inv_mul_iff₀ hs]
  exact ⟨by linarith only [hn,hp,mul_nonneg hC (norm_nonneg x)],
    by linarith only [(abs_le.mp hd).1,mul_le_mul_of_nonneg_right hp (norm_nonneg x)]⟩

theorem change (hC : 0 ≤ C) (hxy : ‖x‖ ≤ ‖y‖)
    (hy : ‖y‖ ≤ Real.exp (-(2*(C+3)))) (hu : ‖u-frequency x • x‖ ≤ C*‖x‖) :
    ‖u-frequency y • normalize x u‖ ≤ 2*‖y-x‖ := by
  by_cases he : x = 0
  · subst x
    have hz : u = 0 := norm_eq_zero.mp (le_antisymm (by simpa using hu) (norm_nonneg _))
    simp [normalize,hz]
  have hu' := (node hC (hxy.trans hy) hu).1
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr he
  have ha : 0 < frequency x := by linarith only [hC,frequency_large (hxy.trans hy) he]
  have ht := Real.log_le_log hp hxy
  have hl : 0 ≤ frequency x-frequency y := by unfold frequency; linarith only [ht]
  have hw : frequency x • normalize x u = u := smul_inv_smul₀ ha.ne' u
  rw [show u-frequency y • normalize x u =
    (frequency x-frequency y) • normalize x u by rw [sub_smul,hw],norm_smul_of_nonneg hl]
  refine (mul_le_mul_of_nonneg_left hu' hl).trans ?_
  unfold frequency
  linarith only [log_gap hp hxy,norm_sub_norm_le y x]

private theorem ordered_pair (hC : 0 ≤ C) (hxy : ‖x‖ ≤ ‖y‖)
    (hy : ‖y‖ ≤ Real.exp (-(2*(C+3)))) (hu : ‖u-frequency x • x‖ ≤ C*‖x‖)
    (he : (frequency (y-x)-C)*‖y-x‖^2 ≤ ⟪y-x,v-u⟫) :
    ‖y-x‖^2/2 ≤ ⟪y-x,normalize y v-normalize x u⟫ := by
  by_cases hd : y-x = 0
  · rw [hd,norm_zero,inner_zero_left]
    norm_num
  have hp := norm_pos_iff.mpr hd
  have hh := (norm_sub_le y x).trans (show ‖y‖+‖x‖ ≤ 2*‖y‖ by linarith only [hxy])
  have hy' : 0 < ‖y‖ := by linarith only [hp,hh]
  have hr := frequency_large hy (norm_pos_iff.mp hy')
  have hs : 0 < frequency y := by linarith only [hr,hC]
  have ht : frequency y ≤ frequency (y-x)+1 := by
    have ht := Real.log_le_log hp hh
    rw [Real.log_mul (by norm_num) hy'.ne'] at ht
    unfold frequency
    linarith only [ht,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hu' := (abs_real_inner_le_norm (y-x) (u-frequency y • normalize x u)).trans
    (mul_le_mul_of_nonneg_left (change hC hxy hy hu) (norm_nonneg _))
  apply (mul_le_mul_iff_right₀ hs).mp
  rw [← real_inner_smul_right,smul_sub,
    show frequency y • normalize y v = v from smul_inv_smul₀ hs.ne' v,
    show v-frequency y • normalize x u = (v-u)+(u-frequency y • normalize x u) by module,
    inner_add_right]
  linarith only [he,(abs_le.mp hu').1,mul_le_mul_of_nonneg_right
    (show frequency y/2 ≤ frequency (y-x)-C-2 by linarith only [hr,ht]) (sq_nonneg ‖y-x‖)]

theorem normalize_pair (hC : 0 ≤ C)
    (hx : ‖x‖ ≤ Real.exp (-(2*(C+3)))) (hy : ‖y‖ ≤ Real.exp (-(2*(C+3))))
    (hu : ‖u-frequency x • x‖ ≤ C*‖x‖) (hv : ‖v-frequency y • y‖ ≤ C*‖y‖)
    (he : (frequency (y-x)-C)*‖y-x‖^2 ≤ ⟪y-x,v-u⟫) :
    ‖y-x‖^2/2 ≤ ⟪y-x,normalize y v-normalize x u⟫ := by
  rcases le_total ‖x‖ ‖y‖ with h|h
  · exact ordered_pair hC h hy hu he
  rw [← neg_sub x y,← neg_sub (normalize x u) (normalize y v),norm_neg,inner_neg_neg]
  refine ordered_pair hC h hx hv ?_
  rw [← neg_sub y x,← neg_sub v u,inner_neg_neg,norm_neg]
  simpa only [frequency,norm_neg] using he

end UniqueCFT.Rigidity.Velocity.LogBound
end

module

public import UniqueCFT.Geometry.Repair.Coverage
public import UniqueCFT.Geometry.Repair.Tip
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The transformed angles and radii are confined to one rectangle.
Both changes of variables have uniformly bounded inverse Jacobians. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RepairArc

open Set Real MeasureTheory RepairRadius
open scoped ENNReal

variable {r β φ : ℝ}

theorem transformed_angle (hr : r ∈ Icc (2:ℝ) 4) (hb : β ∈ Ioc (0:ℝ) (1/100))
    (hφ : φ ∈ Ioo 0 (2*β)) :
    theta r (3*β-φ) ∈ Icc (β/2) (24*β) := by
  have ht : 3*β-φ ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith only [hb.1,hφ.2],by linarith only [hb.2,hφ.1]⟩
  have he := theta_change hr (show 0 ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩) ht ht.1
  rw [theta_zero,sub_zero,sub_zero] at he
  exact ⟨by linarith only [he.1,hφ.2],by linarith only [he.2,hφ.1]⟩

theorem theta_push (hr : r ∈ Icc (2:ℝ) 4) (hb : β ∈ Ioc (0:ℝ) (1/100))
    (f : ℝ → ℝ≥0∞) :
    (∫⁻ φ in Ioo 0 (2*β), f (theta r (3*β-φ))) ≤
      2 * ∫⁻ t in Icc (β/2) (24*β), f t := by
  let G := fun φ => theta r (3*β-φ)
  let S := Ioo 0 (2*β)
  have hu (φ) (hφ : φ ∈ S) : 3*β-φ ∈ Icc (0:ℝ) 1 :=
    sweep_window ⟨hb.1,by linarith only [hb.2]⟩ (Ioo_subset_Icc_self hφ)
  have hd (φ) (hφ : φ ∈ S) : HasDerivWithinAt G (-thetaSpeed r (3*β-φ)) S φ := by
    have hh := ((theta_deriv r (hu φ hφ)).comp φ
      ((hasDerivAt_id' φ).const_sub (3*β))).hasDerivWithinAt (s := S)
    simpa only [Function.comp_def,mul_neg_one] using! hh
  have he : InjOn G S := by
    intro φ hφ t ht h
    exact sub_right_inj.mp ((theta_strict hr).injOn (hu φ hφ) (hu t ht) h)
  have hi : G '' S ⊆ Icc (β/2) (24*β) :=
    image_subset_iff.mpr fun _ hφ => transformed_angle hr hb hφ
  apply le_trans _ (mul_le_mul_of_nonneg_left (lintegral_mono_set (f := f) hi) bot_le)
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd he,
    ← lintegral_const_mul' _ _ (by norm_num)]
  refine setLIntegral_mono' measurableSet_Ioo fun φ hφ => ?_
  change f (G φ) ≤ _
  rw [abs_neg,← mul_assoc]
  refine le_mul_of_one_le_left bot_le ?_
  rw [← show ENNReal.ofReal 2 = 2 by norm_num,← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith only [(thetaSpeed_bounds hr (hu φ hφ)).1,le_abs_self (thetaSpeed r (3*β-φ))])

theorem radius_push (f : ℝ → ℝ≥0∞) :
    (∫⁻ r in Icc (2:ℝ) 4, f (small r)) ≤ 16 * ∫⁻ s in Icc (1/2:ℝ) 2, f s := by
  have hp (r) (hr : r ∈ Icc (2:ℝ) 4) : 0 < angleScale r :=
    (by norm_num : (0:ℝ) < 7/3).trans_le (angleScale_bounds hr).1
  have hd (r) (hr : r ∈ Icc (2:ℝ) 4) :
      HasDerivWithinAt small (1/angleScale r^2) (Icc 2 4) r := by
    have hh : HasDerivAt angleScale (2/3) r := by
      simpa only [angleScale,mul_one] using!
        ((((hasDerivAt_id' r).const_mul 2).div_const 3).const_add 1)
    have ht := (hasDerivAt_id' r).fun_div hh (hp r hr).ne'
    rw [one_mul,show angleScale r - r*(2/3) = 1 by unfold angleScale; ring] at ht
    exact ht.hasDerivWithinAt
  have he : InjOn small (Icc 2 4) := by
    intro r hr t ht h
    have h' := (div_eq_div_iff (hp r hr).ne' (hp t ht).ne').mp h
    unfold angleScale at h'
    linarith only [h']
  have hi : small '' Icc 2 4 ⊆ Icc (1/2:ℝ) 2 := by
    rintro _ ⟨r,hr,rfl⟩
    change r / angleScale r ∈ _
    rw [mem_Icc,le_div_iff₀ (hp r hr),div_le_iff₀ (hp r hr)]
    unfold angleScale
    constructor <;> linarith only [hr.1,hr.2]
  apply le_trans _ (mul_le_mul_of_nonneg_left (lintegral_mono_set (f := f) hi) bot_le)
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc hd he,
    ← lintegral_const_mul' _ _ (by norm_num)]
  refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
  have ht := hp r hr
  rw [abs_of_nonneg (by positivity : 0 ≤ 1 / angleScale r^2),← mul_assoc]
  refine le_mul_of_one_le_left bot_le ?_
  rw [← show ENNReal.ofReal 16 = 16 by norm_num,← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ ht.le (angleScale_bounds hr).2 2]

end UniqueCFT.Geometry.RepairArc
end

module

public import StressTensor.Local.Remote.Test

/-! A local Lipschitz estimate for the noise correction. The linear
part of the estimate sees only one Gaussian projection. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Remote

open Filter MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} {B : ℝ}

theorem exp_sub_le {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a-b| := by
  have h {x y : ℝ} (hx : x ≤ M) : Real.exp x - Real.exp y ≤ Real.exp M * |x-y| := by
    have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
    rw [← Real.exp_add, add_sub_cancel] at ht
    calc
      _ ≤ Real.exp x * (x-y) := by linarith
      _ ≤ Real.exp x * |x-y| := mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx) (abs_nonneg _)
  refine abs_le.mpr ⟨?_, h ha⟩
  have he := h (y := a) hb
  rw [abs_sub_comm] at he
  linarith

theorem cosine_sub_le (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) (y : E) :
    |cosine u y - cosine v y| ≤ Real.exp (B^2/2) * (B * ‖u-v‖ + |⟪u-v,y⟫|) := by
  have hu' := div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu 2)
    (show (0:ℝ) ≤ 2 by norm_num)
  have hv' := div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hv 2)
    (show (0:ℝ) ≤ 2 by norm_num)
  have hd : |‖u‖^2 / 2 - ‖v‖^2 / 2| ≤ B * ‖u-v‖ := by
    rw [← sub_div, sq_sub_sq, abs_div, abs_mul, abs_of_nonneg (add_nonneg
      (norm_nonneg _) (norm_nonneg _)), abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hw := mul_le_mul (add_le_add hu hv) (abs_norm_sub_norm_le u v)
      (abs_nonneg _) (add_nonneg ((norm_nonneg _).trans hu) ((norm_nonneg _).trans hv))
    linarith
  have he := (exp_sub_le hu' hv').trans (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le)
  have hc : |Real.cos ⟪u,y⟫ - Real.cos ⟪v,y⟫| ≤ |⟪u-v,y⟫| := by
    rw [inner_sub_left]
    exact Real.abs_cos_sub_cos_le _ _
  rw [mul_add]
  refine (abs_sub_le _ (Real.exp (‖v‖^2/2) * Real.cos ⟪u,y⟫) _).trans
    (add_le_add ?_ ?_)
  · rw [cosine, ← sub_mul, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans he
  rw [cosine, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (Real.exp_le_exp.mpr hv') hc (abs_nonneg _) (Real.exp_pos _).le

def cosineCost (B : ℝ) :=
  Real.exp (B^2/2)^4 * 3^4 * (B^4 + Ward.gaussianCost 4)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem cosine_sub_fourth (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) :
    (∫ y, (cosine u y - cosine v y)^4 ∂stdGaussian E) ≤ cosineCost B * ‖u-v‖^4 := by
  have hb : 0 ≤ B := (norm_nonneg _).trans hu
  have h (y : E) : (cosine u y - cosine v y)^4 ≤
      (Real.exp (B^2/2)^4 * 3^4) * ((B * ‖u-v‖)^4 + |⟪u-v,y⟫|^4) := by
    rw [← Even.pow_abs (by decide : Even 4)]
    refine (pow_le_pow_left₀ (abs_nonneg _) (cosine_sub_le hu hv y) 4).trans ?_
    rw [mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa only [add_zero,zero_pow (by decide : 4 ≠ 0)] using
      Ward.three_power (mul_nonneg hb (norm_nonneg (u-v))) (abs_nonneg ⟪u-v,y⟫)
        (le_refl (0:ℝ)) 4
  have hi := Ward.integrable_noise (u-v) 4
  refine (integral_mono_of_nonneg (.of_forall fun _ => Even.pow_nonneg (by decide : Even 4) _)
    (((integrable_const ((B * ‖u-v‖)^4)).add hi).const_mul _)
    (.of_forall h)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (integrable_const _) hi,
    integral_const, probReal_univ, one_smul, Ward.noise_moment _ _ (by decide), cosineCost]
  ring

end StressTensor.Local.Remote
end

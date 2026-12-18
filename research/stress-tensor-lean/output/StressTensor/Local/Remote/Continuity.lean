module

public import StressTensor.Local.Remote.Moment
public import StressTensor.Local.Remote.Cosine

/-! Fourth moment continuity despite varying Gaussian report spaces.
The two representatives at any one index may be lifts from different
lattices into that index's common noise space. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Remote

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace

variable {B : ℝ}

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v u' v' : E}

theorem wick_sub (u v u' v' y : E) :
    wick u v y - wick u' v' y = wick (u-u') v y + wick u' (v-v') y := by
  simp only [wick,inner_sub_left,inner_sub_right]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem wick_power_integrable (u v : E) (n : ℕ) :
    Integrable (fun y => |wick u v y|^n) (stdGaussian E) := by
  simpa only [add_zero, Real.norm_eq_abs] using
    (wick_moments u v 0 n (by simp)).integrable_norm_pow'

theorem wick_sub_fourth (hbu : ‖u'‖ ≤ B) (hbv : ‖v‖ ≤ B) :
    (∫ y, (wick u v y - wick u' v' y)^4 ∂stdGaussian E) ≤
      3^4 * ((‖u-u'‖ * B)^4 * wickCost 4 + (B * ‖v-v'‖)^4 * wickCost 4) := by
  have h (y : E) : (wick u v y - wick u' v' y)^4 ≤
      3^4 * (|wick (u-u') v y|^4 + |wick u' (v-v') y|^4) := by
    rw [wick_sub, ← Even.pow_abs (by decide : Even 4)]
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) 4).trans ?_
    simpa only [add_zero, zero_pow (by decide : 4 ≠ 0)] using
      Ward.three_power (abs_nonneg (wick (u-u') v y)) (abs_nonneg (wick u' (v-v') y))
        (le_refl (0:ℝ)) 4
  have hi := wick_power_integrable (u-u') v 4
  have hj := wick_power_integrable u' (v-v') 4
  refine (integral_mono_of_nonneg (.of_forall fun _ => Even.pow_nonneg (by decide : Even 4) _)
    ((hi.add hj).const_mul (3^4)) (.of_forall h)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add hi hj]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · refine (wick_power _ _ (by decide)).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) ?_ _) (wickCost_nonneg _))
    exact mul_le_mul_of_nonneg_left hbv (norm_nonneg _)
  refine (wick_power _ _ (by decide)).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) ?_ _) (wickCost_nonneg _))
  exact mul_le_mul_of_nonneg_right hbu (norm_nonneg _)

end

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
    [∀ n, FiniteDimensional ℝ (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]
    {u u' v v' : ∀ n, E n}

theorem tendsto_wick_fourth
    (hu : Tendsto (fun n => ‖u n-u' n‖) atTop (𝓝 0))
    (hv : Tendsto (fun n => ‖v n-v' n‖) atTop (𝓝 0))
    (hbu : ∀ᶠ n in atTop, ‖u' n‖ ≤ B) (hbv : ∀ᶠ n in atTop, ‖v n‖ ≤ B) :
    Tendsto (fun n => ∫ y, (wick (u n) (v n) y - wick (u' n) (v' n) y)^4
      ∂stdGaussian (E n)) atTop (𝓝 0) := by
  have hl := ((((hu.mul_const B).pow 4).mul_const (wickCost 4)).add
    (((hv.const_mul B).pow 4).mul_const (wickCost 4))).const_mul (3^4)
  simp only [zero_mul, mul_zero, zero_pow (by decide : 4 ≠ 0), add_zero] at hl
  refine squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ =>
    Even.pow_nonneg (by decide : Even 4) _) ?_ hl
  filter_upwards [hbu,hbv] with n hn hm
  exact wick_sub_fourth hn hm

theorem tendsto_cosine_fourth
    (hu : Tendsto (fun n => ‖u n-u' n‖) atTop (𝓝 0))
    (hbu : ∀ᶠ n in atTop, ‖u n‖ ≤ B) (hbu' : ∀ᶠ n in atTop, ‖u' n‖ ≤ B) :
    Tendsto (fun n => ∫ y, (cosine (u n) y - cosine (u' n) y)^4
      ∂stdGaussian (E n)) atTop (𝓝 0) := by
  have hl := (hu.pow 4).const_mul (cosineCost B)
  simp only [zero_pow (by decide : 4 ≠ 0), mul_zero] at hl
  refine squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ =>
    Even.pow_nonneg (by decide : Even 4) _) ?_ hl
  filter_upwards [hbu,hbu'] with n hn hm
  exact cosine_sub_fourth hn hm

end StressTensor.Local.Remote
end

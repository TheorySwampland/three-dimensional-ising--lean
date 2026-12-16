module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A quadratic mixed-increment estimate gives norm differentiability
of a continuous Banach-valued curve. Compare two difference quotients
by first averaging each over the other's interval. The averages agree,
even when the intervals have opposite orientations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.SymmetricSemigroup

open Filter Set MeasureTheory
open scoped Topology Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {h k δ C : ℝ}

private def rate (f : ℝ → E) (h : ℝ) : E := h⁻¹ • (f h - f 0)

private def meanRate (f : ℝ → E) (h k : ℝ) : E :=
  k⁻¹ • ∫ x in (0:ℝ)..k, h⁻¹ • (f (x+h)-f x)

omit [CompleteSpace E] in
private theorem meanRate_comm (hf : Continuous f) (h k : ℝ) :
    meanRate f h k = meanRate f k h := by
  have he (u v : ℝ) :
      meanRate f u v = v⁻¹ • u⁻¹ • ((∫ x in u..v+u, f x) - ∫ x in (0:ℝ)..v, f x) := by
    rw [meanRate,intervalIntegral.integral_smul,
      intervalIntegral.integral_sub ((show Continuous (fun x => f (x+u)) by fun_prop).intervalIntegrable _ _)
        (hf.intervalIntegrable _ _),intervalIntegral.integral_comp_add_right,zero_add]
  rw [he,he,intervalIntegral.integral_interval_sub_interval_comm' (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),add_comm k h,smul_comm]

private theorem meanRate_error (hf : Continuous f) (hC : 0 ≤ C)
    (hb : ∀ x y, |x| < δ → |y| < δ →
      ‖f (x+y)-f x-(f y-f 0)‖ ≤ (C*|x|)*|y|) (hh : |h| < δ) (hk : |k| < δ)
    (hk' : k ≠ 0) : ‖meanRate f h k - rate f h‖ ≤ C * |k| := by
  let G := fun x => h⁻¹ • (f (x+h)-f x)
  have hg : Continuous G := by unfold G; fun_prop
  have he : meanRate f h k - rate f h =
      k⁻¹ • ∫ x in (0:ℝ)..k, (G x - rate f h) := by
    rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const,sub_zero,
      smul_sub,inv_smul_smul₀ hk']
    rfl
  have hu (x : ℝ) (hx : x ∈ Ι (0:ℝ) k) : ‖G x - rate f h‖ ≤ C * |k| := by
    have hx' : |x| ≤ |k| := by simpa using abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hx)
    by_cases hn : h = 0
    · simp only [G,rate,hn,inv_zero,zero_smul,sub_zero,norm_zero]
      exact mul_nonneg hC (abs_nonneg _)
    rw [show G x = _ from rfl,rate,← smul_sub,norm_smul,Real.norm_eq_abs,abs_inv,
      inv_mul_le_iff₀ (abs_pos.mpr hn)]
    exact (hb _ _ (hx'.trans_lt hk) hh).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx' hC) (abs_nonneg h)).trans_eq
        (mul_comm _ _))
  rw [he,norm_smul,Real.norm_eq_abs,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr hk')]
  have hv := intervalIntegral.norm_integral_le_of_norm_le_const hu
  rwa [sub_zero,mul_comm (C*|k|)] at hv

theorem differentiableAt_of_mixed (hf : Continuous f) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hb : ∀ x y, |x| < δ → |y| < δ →
      ‖f (x+y)-f x-(f y-f 0)‖ ≤ (C*|x|)*|y|) :
    DifferentiableAt ℝ f 0 := by
  have hh : Cauchy (Filter.map (rate f) (𝓝[≠] 0)) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε hε => ?_⟩
    let A := {x : ℝ | x ≠ 0 ∧ |x| < δ ∧ C*|x| < ε/2}
    have ha : A ∈ 𝓝[≠] (0:ℝ) := by
      have ht : Tendsto (fun x : ℝ => |x|) (𝓝[≠] 0) (𝓝 0) := by
        simpa only [abs_zero] using (continuous_abs.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
      have he : Tendsto (fun x : ℝ => C*|x|) (𝓝[≠] 0) (𝓝 0) := by
        simpa only [mul_zero] using ht.const_mul C
      exact inter_mem self_mem_nhdsWithin (inter_mem (ht (gt_mem_nhds hδ))
        (he (gt_mem_nhds (half_pos hε))))
    refine ⟨rate f '' A,image_mem_map ha,?_⟩
    rintro _ ⟨x,⟨hx,hx',h₁⟩,rfl⟩ _ ⟨y,⟨hy,hy',h₂⟩,rfl⟩
    rw [dist_eq_norm]
    have hl := meanRate_error hf hC hb hx' hy' hy
    rw [norm_sub_rev] at hl
    have hr := meanRate_error hf hC hb hy' hx' hx
    rw [meanRate_comm hf y x] at hr
    refine (norm_sub_le_norm_sub_add_norm_sub _ (meanRate f x y) _).trans_lt ?_
    linarith only [hl,hr,h₁,h₂]
  obtain ⟨z,hz⟩ := cauchy_map_iff_exists_tendsto.mp hh
  have hd : HasDerivAt f z 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add]
    exact hz
  exact hd.differentiableAt

end UniqueCFT.SymmetricSemigroup
end

module

public import UniqueCFT.Lattice.Report.Lift.Amplitude
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A quadratic estimate passes to a pointwise derivative without
any uniform bound on the difference quotients. Truncating their
squares at the bound for the limiting derivative suffices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open MeasureTheory Filter
open scoped Topology

theorem slope_integral_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : ℝ → X → ℝ} {v : X → ℝ} {B d : ℝ}
    (hd : ∀ x, HasDerivAt (fun z => f z x) (v x) 0)
    (hm : ∀ᶠ z in 𝓝 (0:ℝ), Measurable (f z))
    (hf : ∀ z x, |f z x| ≤ 1) (hv : ∀ x, |v x| ≤ B)
    (he : ∀ᶠ z in 𝓝 (0:ℝ),
      (∫ x, (f z x-f 0 x)^2 ∂μ) ≤ (|z| * d/2)^2) :
    (∫ x, (v x)^2 ∂μ) ≤ (d/2)^2 := by
  let q (z : ℝ) (x : X) := (z⁻¹ * (f z x - f 0 x))^2
  have h₀ : Measurable (f 0) := mem_of_mem_nhds hm
  have hq : ∀ᶠ z in 𝓝 (0:ℝ), Measurable (q z) :=
    hm.mono fun z hz => ((hz.sub h₀).const_mul z⁻¹).pow_const _
  have ht : Tendsto (fun z => ∫ x, min (q z x) (B^2) ∂μ)
      (𝓝[≠] (0:ℝ)) (𝓝 (∫ x, (v x)^2 ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => B^2)
    · filter_upwards [hq.filter_mono nhdsWithin_le_nhds] with z hz
      exact (hz.min measurable_const).aestronglyMeasurable
    · refine .of_forall fun z => .of_forall fun x => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
      exact min_le_right _ _
    · exact integrable_const _
    refine .of_forall fun x => ?_
    have hu : Tendsto (fun z => q z x) (𝓝[≠] (0:ℝ)) (𝓝 ((v x)^2)) := by
      simpa only [zero_add,smul_eq_mul,q] using
        (hasDerivAt_iff_tendsto_slope_zero.mp (hd x)).pow 2
    have hx : (v x)^2 ≤ B^2 := sq_le_sq.mpr ((hv x).trans (le_abs_self _))
    have hx' : Tendsto (fun b => min (q b x) (B^2)) (𝓝[≠] (0:ℝ))
        (𝓝 (min ((v x)^2) (B^2))) := hu.min tendsto_const_nhds
    rw [min_eq_left hx] at hx'
    exact hx'
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,hq.filter_mono nhdsWithin_le_nhds,
    he.filter_mono nhdsWithin_le_nhds] with z hz hzm hze
  have hz' : z ≠ 0 := hz
  have hi : Integrable (q z) μ := by
    apply (integrable_const ((|z⁻¹| * 2)^2)).mono' hzm.aestronglyMeasurable
    refine .of_forall fun x => ?_
    unfold q
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs,abs_mul]
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      ((add_le_add (hf z x) (hf 0 x)).trans_eq (by norm_num))) (abs_nonneg _)
  apply (integral_mono_of_nonneg (.of_forall fun _ => le_min (sq_nonneg _) (sq_nonneg _))
    hi (.of_forall fun _ => min_le_left _ _)).trans
  simp only [q,mul_pow,integral_const_mul]
  apply (mul_le_mul_of_nonneg_left hze (sq_nonneg _)).trans_eq
  rw [div_pow,mul_pow,sq_abs]
  field_simp

end UniqueCFT.Report.Lift
end

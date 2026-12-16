module

public import UniqueCFT.Selection.PotentialDilation
public import UniqueCFT.Selection.PotentialIncrement
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Differentiate the change in angular averaging while the time
center moves. The angular difference vanishes at the base point, so
continuity of the time kernel is sufficient, even on atoms in time. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set Real
open scoped Topology

variable {p v α h x C t : ℝ}

theorem angleFactor.continuous (p v h : ℝ) : Continuous (angleFactor p v h) := by
  have := angleCut.smooth.continuous
  unfold angleFactor
  fun_prop

/-- Bounded first derivative gives a bound on the full difference
quotient, uniform in the normalized angular coordinate. -/
theorem angleFactor.rate_bound (hx : x ∈ Icc (0 : ℝ) 1)
    (hb : ∀ u ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |factorRate p v u y| ≤ C)
    (hh : h ∈ Icc (-1 : ℝ) 1) (hn : h ≠ 0) :
    |h⁻¹ * (angleFactor p v h x - angleFactor p v 0 x)| ≤ C := by
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => angleFactor p v u x) (f' := fun u => factorRate p v u x)
    (fun u _ => (angleFactor.hasDerivAt p v u x).hasDerivWithinAt)
    (fun u hu => (Real.norm_eq_abs _).le.trans (hb u hu x hx)) (convex_Icc (-1) 1)
    (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) hh
  rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hn), mul_comm]
  simpa only [Real.norm_eq_abs, sub_zero] using he

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {τ ξ W : Ω → ℝ}

/-- Angular testing factor against the moving time center. -/
def movingWeight (α p v t : ℝ) (τ ξ W : Ω → ℝ) (h : ℝ) (z : Ω) :=
  angleFactor p v h (ξ z) * (timeKernel α (τ z - (t + h)) * W z)

private theorem timeKernel_translate_unit (hα : 0 < α) (hh : |h| ≤ 1) (u : ℝ) :
    timeKernel α (u - h) ≤ Real.exp α * timeKernel α u := by
  have h' : |-h| ≤ 1 := by rwa [abs_neg]
  exact timeKernel_add hα h' u

theorem shiftedWeight_integrable (hα : 0 < α) (hτ : Measurable τ) (hw : Measurable W)
    (hi : Integrable (fun z => timeKernel α (τ z - t) * W z) μ)
    (hh : h ∈ Icc (-1 : ℝ) 1) :
    Integrable (fun z => timeKernel α (τ z - (t + h)) * W z) μ := by
  apply (hi.abs.const_mul (Real.exp α)).mono'
  · exact (((continuous_timeKernel α).measurable.comp (hτ.sub measurable_const)).mul
      hw).aestronglyMeasurable
  · refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (timeKernel_nonneg hα _),
      abs_of_nonneg (timeKernel_nonneg hα _), ← mul_assoc, ← sub_sub]
    exact mul_le_mul_of_nonneg_right
      (timeKernel_translate_unit hα (abs_le.mpr hh) (τ z - t)) (abs_nonneg _)

theorem movingWeight.integrable (hα : 0 < α) (hτ : Measurable τ) (hξ : Measurable ξ)
    (hw : Measurable W) (hx : ∀ᵐ z ∂μ, ξ z ∈ Icc (0 : ℝ) 1)
    (hi : Integrable (fun z => timeKernel α (τ z - t) * W z) μ)
    (p v : ℝ) (hh : h ∈ Icc (-1 : ℝ) 1) :
    Integrable (movingWeight α p v t τ ξ W h) μ := by
  obtain ⟨C, _, hb⟩ := angleFactor.bounds p v
  refine (shiftedWeight_integrable hα hτ hw hi hh).bdd_mul
    ((angleFactor.continuous p v h).measurable.comp hξ).aestronglyMeasurable (c := C) ?_
  exact hx.mono fun _ hz => (Real.norm_eq_abs _).le.trans (hb h hh _ hz).1

/-- Signed derivative of the angular change alone. The two observations
have the same time shift and agree at displacement zero. -/
theorem movingWeight.difference_derivative (hα : 0 < α) (hτ : Measurable τ) (hξ : Measurable ξ)
    (hw : Measurable W) (hx : ∀ᵐ z ∂μ, ξ z ∈ Icc (0 : ℝ) 1)
    (hi : Integrable (fun z => timeKernel α (τ z - t) * W z) μ) (p v : ℝ) :
    HasDerivAt (fun h => (∫ z, movingWeight α p v t τ ξ W h z ∂μ) -
        (∫ z, movingWeight α p 0 t τ ξ W h z ∂μ))
      (∫ z, factorRate p v 0 (ξ z) * (timeKernel α (τ z - t) * W z) ∂μ) 0 := by
  obtain ⟨C, hC, hb⟩ := angleFactor.bounds p v
  let Q (u : ℝ) (z : Ω) := (u⁻¹ * (angleFactor p v u (ξ z) - angleFactor p v 0 (ξ z))) *
    (timeKernel α (τ z - (t + u)) * W z)
  have hsmall : ∀ᶠ u in 𝓝[≠] (0 : ℝ), u ∈ Icc (-1 : ℝ) 1 ∧ u ≠ 0 :=
    (eventually_nhdsWithin_of_eventually_nhds
      (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one)).and self_mem_nhdsWithin
  have hlim : Tendsto (fun u => ∫ z, Q u z ∂μ) (𝓝[≠] 0)
      (𝓝 (∫ z, factorRate p v 0 (ξ z) * (timeKernel α (τ z - t) * W z) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => C * Real.exp α * |timeKernel α (τ z - t) * W z|) ?_ ?_
      (hi.abs.const_mul _) ?_
    · refine Eventually.of_forall fun u => ?_
      have hc := (angleFactor.continuous p v u).measurable.comp hξ
      have hc' := (angleFactor.continuous p v 0).measurable.comp hξ
      exact ((measurable_const.mul (hc.sub hc')).mul
        (((continuous_timeKernel α).measurable.comp (hτ.sub measurable_const)).mul
          hw)).aestronglyMeasurable
    · filter_upwards [hsmall] with u hu
      filter_upwards [hx] with z hz
      unfold Q
      rw [Real.norm_eq_abs, abs_mul, abs_mul (timeKernel α _), abs_mul (timeKernel α _),
        abs_of_nonneg (timeKernel_nonneg hα _), abs_of_nonneg (timeKernel_nonneg hα _), ← sub_sub]
      have hq := angleFactor.rate_bound hz (fun u hu x hx => (hb u hu x hx).2) hu.1 hu.2
      have hk := timeKernel_translate_unit hα (abs_le.mpr hu.1) (τ z - t)
      refine (mul_le_mul hq (mul_le_mul_of_nonneg_right hk (abs_nonneg _))
        (mul_nonneg (timeKernel_nonneg hα _) (abs_nonneg _)) hC).trans_eq ?_
      ring
    · refine Eventually.of_forall fun z => ?_
      have hd := (angleFactor.hasDerivAt p v 0 (ξ z)).tendsto_slope_zero
      have hc : ContinuousAt (fun u => timeKernel α (τ z - (t + u)) * W z) 0 := by
        have := continuous_timeKernel α
        fun_prop
      simpa only [Q, zero_add, smul_eq_mul, add_zero] using
        hd.mul (hc.tendsto.mono_left nhdsWithin_le_nhds)
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  refine hlim.congr' ?_
  filter_upwards [hsmall] with u hu
  have h₁ := movingWeight.integrable hα hτ hξ hw hx hi p v hu.1
  have h₂ := movingWeight.integrable hα hτ hξ hw hx hi p 0 hu.1
  have hz : movingWeight α p v t τ ξ W 0 = movingWeight α p 0 t τ ξ W 0 := by
    funext z
    simp only [movingWeight, angleFactor.zero]
  rw [zero_add, hz, sub_self, sub_zero, smul_eq_mul, ← integral_sub h₁ h₂,
    ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  simp only [Q, movingWeight, angleFactor, zero_mul, mul_zero]
  ring

end UniqueCFT.Selection
end

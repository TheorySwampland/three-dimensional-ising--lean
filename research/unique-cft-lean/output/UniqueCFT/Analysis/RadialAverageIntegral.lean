module

public import UniqueCFT.Analysis.RadialAverage
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transverse integration in two dimensions. Taking a time difference
before the integral cancels its large-radius tail. No integrability of an
individual equal-time kernel is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Set MeasureTheory MeasureTheory.Measure Real
open scoped Topology

variable {g : ℝ → ℝ} {a b : ℝ}

/-- An antitone tail with zero limit is nonnegative. -/
theorem nonneg_of_antitone_tendsto_zero (hm : AntitoneOn g (Ioi 0))
    (hz : Tendsto g atTop (𝓝 0)) (ha : 0 < a) : 0 ≤ g a := by
  apply le_of_tendsto hz
  filter_upwards [eventually_ge_atTop a] with t ht
  exact hm ha (ha.trans_le ht) ht

private theorem interval_pos_integrable (hc : ContinuousOn g (Ioi 0))
    (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable g volume a b :=
  ContinuousOn.intervalIntegrable_of_Icc hab (hc.mono fun _ hx => ha.trans_le hx.1)

private theorem continuous_shift_positive (hc : ContinuousOn g (Ioi 0)) (ha : 0 < a) :
    ContinuousOn (fun t => g (t + a)) (Ici 0) :=
  hc.comp (continuous_id.add continuous_const).continuousOn fun _ ht => add_pos_of_nonneg_of_pos ht ha

/-- An exact identity for the integral of the difference of two translates.
Both translates may themselves fail to be integrable on the half-line. -/
theorem integral_shift_difference (hc : ContinuousOn g (Ioi 0))
    (hm : AntitoneOn g (Ioi 0)) (hz : Tendsto g atTop (𝓝 0)) (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in Ioi (0 : ℝ), (g (x + a) - g (x + b))) = ∫ u in a..b, g u := by
  let H := fun x => g (x + a) - g (x + b)
  have hb : 0 < b := ha.trans_le hab
  have hca := continuous_shift_positive hc ha
  have hcb := continuous_shift_positive hc hb
  have htop : Tendsto (fun R : ℝ => R + a) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right ha.le) tendsto_id
  have htail : Tendsto (fun R => ∫ u in R+a..R+b, g u) atTop (𝓝 0) := by
    have hlim : Tendsto (fun R => (b-a) * g (R+a)) atTop (𝓝 0) := by
      simpa using (hz.comp htop).const_mul (b-a)
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      exact intervalIntegral.integral_nonneg (add_le_add_right hab R)
        fun _ hx => nonneg_of_antitone_tendsto_zero hm hz
          ((add_pos_of_nonneg_of_pos hR ha).trans_le hx.1)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      have hR' := add_pos_of_nonneg_of_pos hR ha
      have hle : R + a ≤ R + b := by linarith
      have h := intervalIntegral.integral_mono_on (g := fun _ => g (R+a)) hle
        (interval_pos_integrable hc hR' hle) intervalIntegrable_const
        (fun _ hx => hm hR' (hR'.trans_le hx.1) hx.1)
      simpa only [intervalIntegral.integral_const, smul_eq_mul, add_sub_add_left_eq_sub] using h
  have hlim : Tendsto (fun R : ℝ => ∫ x in 0..R, H x) atTop (𝓝 (∫ u in a..b, g u)) := by
    apply Tendsto.congr' _ (show Tendsto _ _ (𝓝 (∫ u in a..b, g u)) by
      simpa only [sub_zero] using (tendsto_const_nhds (x := ∫ u in a..b, g u)).sub htail)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    dsimp only [H]
    rw [intervalIntegral.integral_sub
          (ContinuousOn.intervalIntegrable_of_Icc hR (hca.mono Icc_subset_Ici_self))
          (ContinuousOn.intervalIntegrable_of_Icc hR (hcb.mono Icc_subset_Ici_self)),
        intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_add_right,
        zero_add, zero_add]
    exact (intervalIntegral.integral_interval_sub_interval_comm
      (interval_pos_integrable hc ha (by linarith)) (interval_pos_integrable hc hb (by linarith))
      (interval_pos_integrable hc ha hab)).symm
  have hi : IntegrableOn H (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto (∫ u in a..b, g u) 0
      (fun _ => ((hca.sub hcb).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self) tendsto_id ?_
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hR] at hx
    have hxa := add_pos_of_nonneg_of_pos hx.1 ha
    have hxb := add_pos_of_nonneg_of_pos hx.1 hb
    have hp : 0 ≤ H x := sub_nonneg.mpr (hm hxa hxb (by linarith))
    exact (Real.norm_of_nonneg hp).symm
  exact tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id) hlim

/-- Planar area in the squared-radius variable is π times Lebesgue measure. -/
theorem integral_complex_norm_sq (g : ℝ → ℝ) :
    (∫ z : ℂ, g (‖z‖^2)) = π * ∫ u in Ioi (0 : ℝ), g u := by
  have hr : (∫ u in Ioi (0 : ℝ), g u) =
      2 * ∫ r in Ioi (0 : ℝ), r * g (r^2) := by
    rw [← integral_comp_rpow_Ioi_of_pos (g := g) (by norm_num : (0:ℝ) < 2)]
    norm_num [smul_eq_mul, mul_assoc, integral_const_mul, Real.rpow_two]
  rw [hr, ← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  simp only [Complex.norm_polarCoord_symm, sq_abs, smul_eq_mul]
  have h := setIntegral_prod_mul (μ := volume) (ν := volume)
    (fun r : ℝ => r * g (r^2)) (fun _ : ℝ => (1:ℝ)) (Ioi 0) (Ioo (-π) π)
  simp only [← volume_eq_prod, mul_one, integral_const, measureReal_restrict_apply
    MeasurableSet.univ, univ_inter, volume_real_Ioo_of_le (a := -π) (b := π)
      (by linarith [pi_pos]), smul_eq_mul] at h
  rw [h]
  ring

/-- The spatial cross section of a radial kernel at time t. -/
def radialSlice (K : ℝ → ℝ) (t : ℝ) (z : ℂ) : ℝ :=
  K (√(t^2 + ‖z‖^2))

theorem continuous_radialSlice (hc : ContinuousOn g (Ioi 0)) (ha : 0 < a) :
    Continuous (radialSlice g a) :=
  hc.comp_continuous (continuous_sqrt.comp
    (continuous_const.add (continuous_norm.pow 2))) fun z =>
      sqrt_pos_of_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg ‖z‖))

/-- The radial slice difference has a finite planar integral. The exact
cancellation reduces it to the one-dimensional integral of r times the kernel. -/
theorem integral_radialSlice_sub (hc : ContinuousOn g (Ioi 0))
    (hm : AntitoneOn g (Ioi 0)) (hz : Tendsto g atTop (𝓝 0)) (ha : 0 < a) (hab : a ≤ b) :
    (∫ z : ℂ, (radialSlice g a z - radialSlice g b z)) = 2 * π * ∫ t in a..b, t * g t := by
  let G := fun u : ℝ => g (√u)
  have hG : ContinuousOn G (Ioi 0) :=
    hc.comp continuous_sqrt.continuousOn fun _ hx => sqrt_pos_of_pos hx
  have hanti : AntitoneOn G (Ioi 0) :=
    fun _ hx _ hy h => hm (sqrt_pos_of_pos hx) (sqrt_pos_of_pos hy) (sqrt_le_sqrt h)
  have hid := integral_shift_difference hG hanti (hz.comp tendsto_sqrt_atTop)
    (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le hab 2)
  have hch : (∫ t in a^2..b^2, G t) = 2 * ∫ t in a..b, t * g t := by
    have hder (x : ℝ) (_ : x ∈ uIcc a b) :
        HasDerivAt (fun u : ℝ => u ^ 2) (2*x) x := by
      simpa using hasDerivAt_pow 2 x
    have hcont : ContinuousOn G ((fun u : ℝ => u ^ 2) '' uIcc a b) := by
      refine hG.mono ?_
      rintro _ ⟨u, hu, rfl⟩
      rw [uIcc_of_le hab] at hu
      exact sq_pos_of_pos (ha.trans_le hu.1)
    rw [← intervalIntegral.integral_comp_mul_deriv' (f' := fun x => 2*x)
      hder (continuous_const.mul continuous_id).continuousOn hcont,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    simp only [Function.comp_apply, G, sqrt_sq (ha.le.trans hx.1)]
    ring
  have he := integral_complex_norm_sq fun u => G (u + a^2) - G (u + b^2)
  rw [hid, hch] at he
  simpa only [radialSlice, G, add_comm (‖_‖ ^ 2), ← mul_assoc, mul_comm π (2 : ℝ)] using he

/-- Integrability is automatic for the slice difference, even when the
individual spatial integrals diverge. -/
theorem integrable_radialSlice_sub (hc : ContinuousOn g (Ioi 0))
    (hm : AntitoneOn g (Ioi 0)) (hz : Tendsto g atTop (𝓝 0)) (ha : 0 < a) (hab : a < b) :
    Integrable (fun z : ℂ => radialSlice g a z - radialSlice g b z) volume := by
  rcases (nonneg_of_antitone_tendsto_zero hm hz ha).eq_or_lt with he | hp
  · have hzero (t : ℝ) (ht : a ≤ t) (z : ℂ) : radialSlice g t z = 0 := by
      have htz : a ≤ √(t^2 + ‖z‖^2) := by
        refine ht.trans ?_
        simpa [sqrt_sq (ha.le.trans ht)] using
          sqrt_le_sqrt (show t^2 ≤ t^2 + ‖z‖^2 from le_add_of_nonneg_right (sq_nonneg _))
      exact le_antisymm ((hm ha (ha.trans_le htz) htz).trans he.ge)
        (nonneg_of_antitone_tendsto_zero hm hz (ha.trans_le htz))
    simp only [hzero a le_rfl, hzero b hab.le, sub_zero]
    exact integrable_zero _ _ _
  · have hpos : 0 < ∫ t in a..b, t * g t := by
      refine intervalIntegral.integral_pos hab
        (continuousOn_id.mul (hc.mono fun _ hx => ha.trans_le hx.1)) ?_
        ⟨a, left_mem_Icc.mpr hab.le, mul_pos ha hp⟩
      intro t ht
      have ht' := ha.trans ht.1
      exact mul_nonneg ht'.le (nonneg_of_antitone_tendsto_zero hm hz ht')
    by_contra hn
    have he := integral_radialSlice_sub hc hm hz ha hab.le
    rw [integral_undef hn] at he
    exact (mul_pos (mul_pos two_pos pi_pos) hpos).ne he

end UniqueCFT
end

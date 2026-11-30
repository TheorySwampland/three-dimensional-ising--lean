module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Complex power integral of a finite measure

The positive real power moments of a finite measure on the unit interval extend
holomorphically to the right half-plane. On each smaller half-plane the derivative
of the integrand is bounded uniformly, including for measures with an atom at zero.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace NonzeroQFT

local notation "U" => Set.Icc (0 : ℝ) 1

/-- The complex power integral whose restriction to positive real exponents is
the continuous-parameter moment function. -/
def unitIntervalPowerIntegral (ν : FiniteMeasure U) (z : ℂ) : ℂ :=
  ∫ x, ((x : ℝ) : ℂ) ^ z ∂(ν : Measure U)

theorem unitIntervalPowerIntegral_ofReal (ν : FiniteMeasure U) (t : ℝ) :
    unitIntervalPowerIntegral ν t = ((∫ x, (x : ℝ) ^ t ∂(ν : Measure U) : ℝ) : ℂ) := by
  unfold unitIntervalPowerIntegral
  rw [← integral_complex_ofReal]
  exact integral_congr_ae (ae_of_all _ fun x => (Complex.ofReal_cpow x.2.1 t).symm)

/-- The real power moment bounds the complex integral on its vertical line. -/
theorem norm_unitIntervalPowerIntegral_le (ν : FiniteMeasure U) (z : ℂ) (hz : 0 < z.re) :
    ‖unitIntervalPowerIntegral ν z‖ ≤ ∫ x, (x : ℝ) ^ z.re ∂(ν : Measure U) := by
  refine (norm_integral_le_integral_norm (fun x : U => ((x : ℝ) : ℂ) ^ z)).trans_eq ?_
  exact integral_congr_ae (ae_of_all _ fun x =>
    Complex.norm_cpow_eq_rpow_re_of_nonneg x.2.1 hz.ne')

private lemma norm_power_mul_log_le {x a : ℝ} {z : ℂ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (ha : 0 < a) (hza : a ≤ z.re) : ‖(x : ℂ) ^ z * Complex.log (x : ℂ)‖ ≤ a⁻¹ := by
  rcases hx.eq_or_lt with hx | hx
  · subst x
    simp [ha.le]
  rw [mul_comm, norm_mul, ← Complex.ofReal_log hx.le, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos hx,
    ← abs_of_nonneg (Real.rpow_nonneg hx.le z.re), ← abs_mul]
  exact (Real.abs_log_mul_self_rpow_lt x z.re hx hx1 (ha.trans_le hza)).le.trans
    (by simpa only [one_div] using (inv_le_inv₀ (ha.trans_le hza) ha).2 hza)

/-- Holomorphy of the unit-interval power integral in the open right half-plane. -/
theorem differentiableOn_unitIntervalPowerIntegral (ν : FiniteMeasure U) :
    DifferentiableOn ℂ (unitIntervalPowerIntegral ν) {z : ℂ | 0 < z.re} := by
  intro z hz
  change 0 < z.re at hz
  let a := z.re / 2
  have ha : 0 < a := half_pos hz
  have hs : {w : ℂ | a < w.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (half_lt_self hz)
  let F (w : ℂ) (x : U) := ((x : ℝ) : ℂ) ^ w
  let G (w : ℂ) (x : U) := F w x * Complex.log ((x : ℝ) : ℂ)
  have hcont (w : ℂ) (hw : 0 < w.re) : Continuous (F w) :=
    (Complex.continuous_ofReal_cpow_const hw).comp continuous_subtypeVal
  apply DifferentiableAt.differentiableWithinAt
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (ν : Measure U))
    (F := F) (F' := G) (bound := fun _ => a⁻¹) hs ?_ ?_ ?_ ?_
      (integrable_const _) ?_).2.differentiableAt
  · filter_upwards [hs] with w hw
    exact (hcont w (ha.trans hw)).aestronglyMeasurable
  · exact (hcont z hz).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact ((hcont z hz).measurable.mul measurable_subtypeVal.complex_ofReal.clog).aestronglyMeasurable
  · exact ae_of_all _ fun x w hw => norm_power_mul_log_le x.2.1 x.2.2 ha (le_of_lt hw)
  · refine ae_of_all _ fun x w hw => (Complex.hasStrictDerivAt_const_cpow (.inr ?_)).hasDerivAt
    exact fun he => (ha.trans hw).ne' (by simp [he])

end NonzeroQFT

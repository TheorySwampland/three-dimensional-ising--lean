module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Multiplicative limits of ratios under a change of scale. Measurability
on logarithmic scales excludes discontinuous solutions of Cauchy's equation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory
open scoped Topology

/-- Multiplication by a fixed positive number preserves the right-hand
limit at zero. -/
theorem tendsto_pos_mul_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun a : ℝ => r * a) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [mul_zero, id_eq] using
      (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul r
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact mul_pos hr ha

/-- A measurable positive character of the additive real line is exponential. -/
theorem exists_exp_of_measurable_mul (F : ℝ → ℝ) (hm : Measurable F)
    (hp : ∀ t, 0 < F t) (hmul : ∀ s t, F (s + t) = F s * F t) :
    ∃ Δ : ℝ, ∀ t : ℝ, F t = Real.exp (t * Δ) := by
  have hadd (s t : ℝ) : Real.log (F (s + t)) = Real.log (F s) + Real.log (F t) := by
    rw [hmul, Real.log_mul (hp _).ne' (hp _).ne']
  let A : ℝ →+ ℝ :=
    { toFun := fun t => Real.log (F t)
      map_add' := hadd
      map_zero' := by simpa using hadd 0 0 }
  have hc : Continuous A := Measure.AddMonoidHom.continuous_of_measurable A hm.log
  refine ⟨A 1, fun t => ?_⟩
  have he : Real.log (F t) = t * A 1 := by
    change A t = t * A 1
    simpa only [smul_eq_mul, mul_one] using map_real_smul A hc t 1
  rw [← he, Real.exp_log (hp _)]

/-- Regular variation at zero follows when every positive scale ratio
has a finite, strictly positive limit and the original function is Borel
on positive scales. No convergence of the slowly varying factor is required. -/
theorem exists_rpow_of_positive_scale_ratios (Z : ℝ → ℝ)
    (hmeas : ∀ a : ℝ, 0 < a → Measurable (fun t : ℝ => Z (Real.exp t * a)))
    (hlim : ∀ r : ℝ, 0 < r → ∃ q : ℝ, 0 < q ∧
      Tendsto (fun a => Z (r * a) / Z a) (𝓝[>] 0) (𝓝 q)) :
    ∃ Δ : ℝ, ∀ r : ℝ, 0 < r →
      Tendsto (fun a => Z (r * a) / Z a) (𝓝[>] 0) (𝓝 (r ^ Δ)) := by
  choose F hp hf using fun t : ℝ => hlim (Real.exp t) (Real.exp_pos t)
  have hmeasF : Measurable F := by
    obtain ⟨a, _, ha, hzero⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    have ht : Tendsto a atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hzero, Eventually.of_forall ha⟩
    exact measurable_of_tendsto_metrizable
      (fun n => (hmeas (a n) (ha n)).div_const (Z (a n)))
      (tendsto_pi_nhds.mpr fun t => (hf t).comp ht)
  have hmul (s t : ℝ) : F (s + t) = F s * F t := by
    have ht := tendsto_pos_mul_zero (Real.exp_pos t)
    refine tendsto_nhds_unique_of_eventuallyEq (hf (s + t)) (((hf s).comp ht).mul (hf t)) ?_
    filter_upwards [(hf t).eventually_const_lt (hp t)] with a ha
    have hn : Z (Real.exp t * a) ≠ 0 := by
      intro hz
      rw [hz, zero_div] at ha
      exact lt_irrefl _ ha
    simp only [Function.comp_apply, Real.exp_add, mul_assoc, div_mul_div_cancel₀ hn]
  obtain ⟨Δ, hΔ⟩ := exists_exp_of_measurable_mul F hmeasF hp hmul
  refine ⟨Δ, fun r hr => ?_⟩
  simpa only [Real.exp_log hr, hΔ, Real.rpow_def_of_pos hr] using hf (Real.log r)

end UniqueCFT
end


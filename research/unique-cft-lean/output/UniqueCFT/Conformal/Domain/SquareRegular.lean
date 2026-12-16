module

public import UniqueCFT.Conformal.Domain.SquareTest
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Restoring the conditional measure inequality from bounded tests.
The receiving space may be any metric space with its Borel sigma algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MetricSpace X] [BorelSpace X] {μ : Measure Ω} [IsFiniteMeasure μ]
    {p : Ω → X} {F : Ω → ℝ} {B : ℝ}

theorem SquareTest.closed (h : SquareTest μ p F B) (hp : Measurable p) (hF : Measurable F)
    {K : Set X} (hK : IsClosed K) :
    (μ.withDensity (fun ω => ENNReal.ofReal (F ω ^ 2))).map p K ≤
      ENNReal.ofReal (B^2) * μ.map p K := by
  let δ (n : ℕ) := (1 : ℝ) / (n + 1)
  have hd (n : ℕ) : 0 < δ n := by unfold δ; positivity
  let g (n : ℕ) (x : X) : ℝ := thickenedIndicator (hd n) K x
  have ht : Tendsto (fun n => ∫ ω, g n (p ω) ∂μ) atTop (𝓝 ((μ.map p).real K)) := by
    have hm (n : ℕ) : Measurable (g n) :=
      (NNReal.continuous_coe.comp (thickenedIndicator (hd n) K).continuous).measurable
    have hu := tendsto_integral_thickenedIndicator_of_isClosed (μ.map p) hK hd
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact hu.congr fun n => integral_map hp.aemeasurable (hm n).aestronglyMeasurable
  have hm := ENNReal.tendsto_ofReal (ht.const_mul (B ^ 2))
  rw [ENNReal.ofReal_mul (sq_nonneg _), measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)] at hm
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hm
  refine Eventually.of_forall fun n => ?_
  have hc : Continuous (g n) :=
    NNReal.continuous_coe.comp (thickenedIndicator (hd n) K).continuous
  have hb (x : X) : g n x ∈ Icc (0 : ℝ) 1 :=
    ⟨NNReal.coe_nonneg _, by exact_mod_cast thickenedIndicator_le_one (hd n) K x⟩
  refine le_trans ?_ (h.untruncate hp hF hc hb)
  rw [Measure.map_apply hp hK.measurableSet,
    withDensity_apply _ (hp hK.measurableSet), ← lintegral_indicator (hp hK.measurableSet)]
  apply lintegral_mono
  intro ω
  by_cases hω : p ω ∈ K
  · rw [indicator_of_mem (show ω ∈ p ⁻¹' K from hω)]
    simp only [g, thickenedIndicator_one (hd n) K hω, NNReal.coe_one, mul_one, le_refl]
  · rw [indicator_of_notMem (show ω ∉ p ⁻¹' K from hω)]
    exact bot_le

theorem SquareTest.conditionalSecond (h : SquareTest μ p F B)
    (hp : Measurable p) (hF : Measurable F) : ConditionalSecond μ p F B := by
  let ν := (μ.withDensity (fun ω => ENNReal.ofReal (F ω ^ 2))).map p
  have hν : IsFiniteMeasure ν :=
    ⟨(h.closed hp hF isClosed_univ).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))⟩
  change ν ≤ ENNReal.ofReal (B^2) • μ.map p
  apply Measure.le_iff.mpr
  intro K hK
  rw [hK.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top ν K)]
  refine iSup_le fun T => iSup_le fun hT => iSup_le fun hc => ?_
  rw [smul_apply, smul_eq_mul]
  exact (h.closed hp hF hc).trans (mul_le_mul_of_nonneg_left (measure_mono hT) bot_le)

end UniqueCFT.Diamond.Domain
end

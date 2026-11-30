module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! Domination of locally finite measures on open sets by testing against smooth cutoffs. -/

@[expose] public section

namespace NonzeroQFT

open MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {μ ν : Measure E} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
  {U : Set E}

private theorem measure_isCompact_le_of_integral_contDiff_le (hU : IsOpen U)
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      (∀ x, 0 ≤ f x) → (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) : μ K ≤ ν K := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hνK => ?_
  obtain ⟨V, hKV, hV, hνV⟩ := exists_isOpen_le_add K ν (ne_of_gt (ENNReal.coe_lt_coe.mpr hε))
  obtain ⟨W, hW, hKW, hWV, hWcompact⟩ :=
    exists_open_between_and_isCompact_closure hK (hV.inter hU) (subset_inter hKV hKU)
  obtain ⟨f, hf, hf01, hfW, hfK⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hW hK.isClosed hKW
  have hfcompact : HasCompactSupport f := by
    change IsCompact (closure (Function.support f))
    rwa [hfW]
  have hfU : tsupport f ⊆ U := by
    change closure (Function.support f) ⊆ U
    rw [hfW]
    exact hWV.trans inter_subset_right
  have hWV' : W ⊆ V := subset_closure.trans (hWV.trans inter_subset_left)
  have hνV' : ν V < ⊤ := hνV.trans_lt (ENNReal.add_lt_top.mpr ⟨hνK, ENNReal.coe_lt_top⟩)
  have h_lower (x : E) : K.indicator 1 x ≤ f x := by
    by_cases hx : x ∈ K
    · simp [hx, (hfK x).mp hx]
    · simp [hx, (hf01 (Set.mem_range_self x)).1]
  have h_upper (x : E) : f x ≤ V.indicator 1 x := by
    by_cases hx : x ∈ W
    · simp [hWV' hx, (hf01 (Set.mem_range_self x)).2]
    · have hzero : f x = 0 := Function.notMem_support.mp (hfW ▸ hx)
      simp [hzero, Set.indicator_nonneg]
  have hreal : μ.real K ≤ ν.real V := by
    calc
      μ.real K = ∫ x, K.indicator 1 x ∂μ :=
        (integral_indicator_one hK.measurableSet).symm
      _ ≤ ∫ x, f x ∂μ := by
        apply integral_mono _ (hf.continuous.integrable_of_hasCompactSupport hfcompact) h_lower
        exact (continuousOn_const.integrableOn_compact hK).integrable_indicator hK.measurableSet
      _ ≤ ∫ x, f x ∂ν := h f hf hfcompact hfU (fun x => (hf01 (Set.mem_range_self x)).1)
      _ ≤ ∫ x, V.indicator 1 x ∂ν := by
        apply integral_mono (hf.continuous.integrable_of_hasCompactSupport hfcompact) _ h_upper
        exact (integrableOn_const hνV'.ne).integrable_indicator hV.measurableSet
      _ = ν.real V := integral_indicator_one hV.measurableSet
  exact ((ENNReal.toReal_le_toReal hK.measure_lt_top.ne hνV'.ne).mp hreal).trans hνV

/-- Nonnegative smooth tests with compact support in an open set determine measure domination
on that open set. -/
theorem measure_restrict_le_of_integral_contDiff_le (hU : IsOpen U)
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      (∀ x, 0 ≤ f x) → (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν) :
    μ.restrict U ≤ ν.restrict U := by
  apply Measure.le_iff.2
  intro A hA
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
    (hA.inter hU.measurableSet).measure_eq_iSup_isCompact μ]
  exact iSup_le fun K => iSup_le fun hKA => iSup_le fun hK =>
    (measure_isCompact_le_of_integral_contDiff_le hU h hK (hKA.trans inter_subset_right)).trans
      (measure_mono hKA)

/-- A uniform integral bound on nonnegative smooth tests gives the corresponding
bound on restricted measures. -/
theorem measure_restrict_le_smul_of_integral_contDiff_le
    (μ ν : Measure E) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (hU : IsOpen U) (C : ℝ≥0)
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      (∀ x, 0 ≤ f x) → (∫ x, f x ∂μ) ≤ (C : ℝ) * ∫ x, f x ∂ν) :
    μ.restrict U ≤ (C : ℝ≥0∞) • ν.restrict U := by
  let := ν.isLocallyFiniteMeasure_smul (ENNReal.coe_ne_top (r := C))
  rw [← Measure.restrict_smul]
  apply measure_restrict_le_of_integral_contDiff_le hU
  intro f hf hc hs hn
  rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]
  exact h f hf hc hs hn

end NonzeroQFT

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Tail control of a continuous real observable under weak convergence. -/

public section
namespace NonzeroQFT

open Filter MeasureTheory
open scoped ENNReal Topology

/-- Under weak convergence, each continuous real observable has uniformly small tails
on all sufficiently late laws. -/
theorem exists_eventually_measureReal_abs_ge_le_of_tendsto
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X} {g : X → ℝ}
    (hμ : Tendsto μs atTop (𝓝 μ)) (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ j in atTop, (μs j).toMeasure.real {x | R ≤ |g x|} ≤ ε := by
  let tail (n : ℕ) : Set ℝ := {r | (n : ℝ) ≤ |r|}
  have hclosed (n : ℕ) : IsClosed (tail n) := isClosed_le continuous_const continuous_abs
  have hanti : Antitone tail := by
    intro m n hmn r hr
    change (m : ℝ) ≤ |r|
    exact (Nat.cast_le.mpr hmn).trans hr
  have hempty : ⋂ n, tail n = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨n, hn⟩ := exists_nat_gt |r|
    exact (not_le_of_gt hn) (Set.mem_iInter.mp hr n)
  have hzero : Tendsto (fun n => (μ.map g).toMeasure (tail n)) atTop (𝓝 0) := by
    simpa [Function.comp_def, hempty] using
      (tendsto_measure_iInter_atTop (μ := (μ.map g).toMeasure)
        (fun n => (hclosed n).measurableSet.nullMeasurableSet) hanti
        ⟨0, measure_ne_top _ _⟩)
  obtain ⟨n, hn⟩ := (hzero.eventually_lt_const (ENNReal.ofReal_pos.mpr hε)).exists
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μs μ hμ hg
  have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hmap (hclosed n)
  refine ⟨n, Nat.cast_nonneg n, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt (hlimsup.trans_lt hn)] with j hj
  rw [(μs j).map_apply' hg.measurable.aemeasurable (hclosed n).measurableSet] at hj
  exact (ENNReal.toReal_lt_of_lt_ofReal hj).le

end NonzeroQFT

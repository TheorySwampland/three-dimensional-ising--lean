module

public import QFTModel.Ising3D.Definition
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith

/-! Escape of every deterministic translate from all compact sets.
The mesh may approach zero along any nontrivial filter. -/

@[expose] public section
namespace StressTensor.IsingIII.Fluctuation

open Filter MeasureTheory QFTModel.Ising3D
open scoped Topology

variable (ν : CriticalState) (Z : ℝ → SpinConfiguration → ℝ)
    (hZ : ∀ a : ℝ, 0 < a → Measurable (Z a))
    (h : ∃ M : ℝ, 0 < M ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ b L : ℝ, 0 ≤ L →
      ν.val.toMeasure.real {σ | |Z a σ - b| ≤ L} ≤ M * (1 + L) * a ^ (3 / 2 : ℝ))

include h in
/-- Any deterministic recentering loses all its mass in each fixed compact set. -/
theorem escape_compact (b : ℝ → ℝ) (K : Set ℝ) (hK : IsCompact K) :
    Tendsto (fun a => ν.val.toMeasure.real {σ | Z a σ - b a ∈ K})
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨M, _, hM⟩ := h
  obtain ⟨L, hL, hKL⟩ := hK.isBounded.subset_closedBall_lt 0 0
  have hp : 0 < (3 / 2 : ℝ) := by norm_num
  have ht : Tendsto (fun a : ℝ => M * (1 + L) * a ^ (3 / 2 : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne', mul_zero] using
      (((Real.continuous_rpow_const hp.le).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul (M * (1 + L))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hM] with a ha
  refine (measureReal_mono ?_).trans (ha (b a) L hL.le)
  intro σ hσ
  simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero, Set.mem_ofPred_eq] using hKL hσ

include hZ h in
/-- Even along a vanishing subnet the translated pushforward laws cannot be tight. -/
theorem not_tight_translates (b : ℝ → ℝ) {ι : Type*} {l : Filter ι} [l.NeBot]
    (a : ι → ℝ) (ha : Tendsto a l (𝓝[>] (0 : ℝ))) :
    ¬ IsTightMeasureSet (Set.range fun i =>
      Measure.map (fun σ => Z (a i) σ - b (a i)) ν.val.toMeasure) := by
  intro ht
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨K, hK, hbound⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
    (ENNReal.ofReal (1 / 2)) (ENNReal.ofReal_pos.mpr hhalf)
  have hsmall := ((escape_compact ν Z h b K hK).comp ha).eventually_lt_const hhalf
  have hpos : ∀ᶠ i in l, 0 < a i := ha.eventually self_mem_nhdsWithin
  obtain ⟨i, hi, hi'⟩ := (hsmall.and hpos).exists
  let f (σ : SpinConfiguration) := Z (a i) σ - b (a i)
  have hf : Measurable f := (hZ _ hi').sub measurable_const
  have hc := hbound _ (Set.mem_range_self i)
  rw [Measure.map_apply hf hK.measurableSet.compl, Set.preimage_compl] at hc
  have hc' : ν.val.toMeasure.real (f ⁻¹' K)ᶜ ≤ 1 / 2 :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hhalf.le).mp hc
  rw [probReal_compl_eq_one_sub (hK.measurableSet.preimage hf)] at hc'
  change ν.val.toMeasure.real (f ⁻¹' K) < 1 / 2 at hi
  linarith

end StressTensor.IsingIII.Fluctuation

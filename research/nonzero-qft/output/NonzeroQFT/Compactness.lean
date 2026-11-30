module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Limit
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Subsequence extraction in an auxiliary metric space, followed by continuous realization in the strong dual. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

/-- Coordinate-space formulation of the Hilbert estimates in §2 of the variance-field
manuscript. There the carrier is the negative Hermite space of order six and the energy
is the squared negative norm of order five, extended by infinity. -/
structure CutoffRealization (laws : ℕ → FieldLaw) where
  Carrier : Type
  [metric : MetricSpace Carrier]
  [secondCountable : SecondCountableTopology Carrier]
  [measurableSpace : MeasurableSpace Carrier]
  [borelSpace : BorelSpace Carrier]
  cutoff : ℕ → ProbabilityMeasure Carrier
  realize : C(Carrier, TemperedField)
  law_eq : ∀ j, (cutoff j).map realize = laws j
  energy : Carrier → ℝ≥0∞
  measurable_energy : Measurable energy
  compact_sublevel : ∀ R : ℝ≥0, IsCompact {u | energy u ≤ R}
  bounded_energy : ∃ C : ℝ≥0, ∀ j, (∫⁻ u, energy u ∂(cutoff j).toMeasure) ≤ C

attribute [instance] CutoffRealization.metric CutoffRealization.secondCountable
  CutoffRealization.measurableSpace CutoffRealization.borelSpace

/-- Markov's inequality turns a bound on the mean energy into uniform compact containment. -/
theorem CutoffRealization.isTight {laws : ℕ → FieldLaw} (R : CutoffRealization laws) :
    IsTightMeasureSet {((ρ : ProbabilityMeasure R.Carrier) : Measure R.Carrier) |
      ρ ∈ range R.cutoff} := by
  obtain ⟨C, hC⟩ := R.bounded_energy
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases ht : ε = ∞
  · exact ⟨∅, isCompact_empty, by simp [ht]⟩
  let δ := ε.toNNReal
  have hd : 0 < δ := ENNReal.toNNReal_pos hε.ne' ht
  let B : ℝ≥0 := (C + 1) / δ
  have hB : 0 < B := div_pos (by positivity) hd
  refine ⟨{u | R.energy u ≤ B}, R.compact_sublevel B, ?_⟩
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  calc
    (R.cutoff j).toMeasure {u | R.energy u ≤ B}ᶜ ≤
        (R.cutoff j).toMeasure {u | ↑B ≤ R.energy u} := by
          apply measure_mono
          intro u hu
          exact (lt_of_not_ge (show ¬ R.energy u ≤ B from hu)).le
    _ ≤ (∫⁻ u, R.energy u ∂(R.cutoff j).toMeasure) / B :=
      meas_ge_le_lintegral_div R.measurable_energy.aemeasurable (by exact_mod_cast hB.ne') ENNReal.coe_ne_top
    _ ≤ (C : ℝ≥0∞) / B := by gcongr; exact hC j
    _ ≤ ε := by
      rw [← ENNReal.coe_toNNReal ht, ← ENNReal.coe_div hB.ne', ENNReal.coe_le_coe]
      apply (div_le_iff₀ hB).2
      dsimp [B, δ]
      rw [mul_comm, div_mul_cancel₀ _ hd.ne']
      exact le_self_add

/-- Prokhorov's theorem is applied in the separable metric carrier. Continuity of
realization then gives weak convergence on the specified strong Schwartz dual. -/
theorem CutoffRealization.exists_tendsto_subseq {laws : ℕ → FieldLaw} (R : CutoffRealization laws) :
    ∃ (k : ℕ → ℕ) (μ : FieldLaw), StrictMono k ∧ Tendsto (laws ∘ k) atTop (𝓝 μ) := by
  have hc := isCompact_closure_of_isTightMeasureSet R.isTight
  obtain ⟨ρ, _, k, hk, hρ⟩ := hc.tendsto_subseq (fun j => subset_closure (mem_range_self j))
  refine ⟨k, ρ.map R.realize, hk, ?_⟩
  exact (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hρ R.realize.continuous).congr
    (fun j => R.law_eq (k j))

theorem CutoffRealization.exists_probeTangent {ν : ProbabilityMeasure SpinConfiguration}
    {p : NormalizationProbe} {a : ℕ → ℝ} (R : CutoffRealization (probeFieldLaw ν p ∘ a))
    (ha : IsMesh a) :
    ∃ (k : ℕ → ℕ) (μ : FieldLaw), StrictMono k ∧ IsProbeTangent ν p (a ∘ k) μ := by
  obtain ⟨k, μ, hk, hμ⟩ := R.exists_tendsto_subseq
  exact ⟨k, μ, hk, ⟨fun j => ha.1 (k j), ha.2.comp hk.tendsto_atTop⟩, hμ⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end

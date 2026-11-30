module

public import NonzeroQFT.Magnetization
public import NonzeroQFT.MomentMarginal

/-! Finite-cutoff integrability and the one-test moment estimate needed at fine meshes. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory

/-- Continuous observables of a single positive-mesh magnetization law are integrable,
because the field is a continuous image of the compact spin configuration space. -/
theorem integrable_probeFieldLaw_of_continuous (ν : ProbabilityMeasure SpinConfiguration)
    (p : NormalizationProbe) {a : ℝ} (ha : 0 < a) {g : TemperedField → ℝ}
    (hg : Continuous g) : Integrable g (probeFieldLaw ν p a).toMeasure := by
  have hc : Continuous (normalizedMagnetization ν p a) :=
    (continuous_const_smul (normalization ν p a)⁻¹).comp (continuous_rawMagnetization ha)
  rw [probeFieldLaw, ProbabilityMeasure.toMeasure_map]
  apply (integrable_map_measure hg.measurable.aestronglyMeasurable hc.measurable.aemeasurable).2
  exact (hg.comp hc).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- At every fixed even order and every fixed Schwartz test, the finite-cutoff moments
are bounded from above on a tail of the chosen sequence. -/
def HasUniformProbeMarginalBounds (ν : ProbabilityMeasure SpinConfiguration)
    (p : NormalizationProbe) (a : ℕ → ℝ) : Prop :=
  ∀ (k : ℕ) (f : RealTest), ∃ C : ℝ, ∀ᶠ j in atTop,
    (∫ ω : TemperedField, (ω f) ^ (2 * k) ∂(probeFieldLaw ν p (a j)).toMeasure) ≤ C

/-- The one-test estimates on fine meshes imply the mixed product estimates needed
for the full weak-to-moment transfer. -/
theorem HasUniformProbeMarginalBounds.mixed {ν : ProbabilityMeasure SpinConfiguration}
    {p : NormalizationProbe} {a : ℕ → ℝ} (h : HasUniformProbeMarginalBounds ν p a)
    (hpos : ∀ j, 0 < a j) : HasUniformProbeMomentBounds ν p a := by
  apply HasUniformProbeMomentBounds.of_even_marginals
  intro k f
  let m (j : ℕ) := ∫ ω : TemperedField, (ω f) ^ (2 * k) ∂(probeFieldLaw ν p (a j)).toMeasure
  have hb : atTop.IsBoundedUnder (· ≤ ·) m := h k f
  obtain ⟨C, hC⟩ := hb.bddAbove_range
  refine ⟨C, fun j => ⟨?_, hC (Set.mem_range_self j)⟩⟩
  exact integrable_probeFieldLaw_of_continuous ν p (hpos j)
    ((continuous_eval_const f : Continuous (fun ω : TemperedField => ω f)).pow _)

end ConstructiveQFT.Model.Ising3D.ScalingLimit

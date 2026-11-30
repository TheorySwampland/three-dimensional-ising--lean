module

public import NonzeroQFT.Magnetization

/-! Ferromagnetic moment estimates in the units of a normalization probe. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory

/-- The Lebowitz fourth-moment bound and the GKS/GHS even-moment bounds from
`moment-transfer.md`, Eqs. (3.1)–(3.2) and §4, for the raw lattice field. -/
structure FerromagneticMomentEstimates (ν : ProbabilityMeasure SpinConfiguration) : Prop where
  fourth : ∀ (a : ℝ), 0 < a → ∀ (g : RealTest), (∀ x, 0 ≤ g x) →
    (∫ σ, (rawMagnetization a σ g) ^ 4 ∂ν.toMeasure) ≤
      3 * (∫ σ, (rawMagnetization a σ g) ^ 2 ∂ν.toMeasure) ^ 2
  envelope : ∀ f : RealTest, ∃ g : RealTest, (∀ x, |f x| ≤ g x) ∧
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a →
      (∫ σ, (rawMagnetization a σ f) ^ (2 * k) ∂ν.toMeasure) ≤
        C * (∫ σ, (rawMagnetization a σ g) ^ 2 ∂ν.toMeasure) ^ k

private theorem probeFieldLaw_pow_integral (ν : ProbabilityMeasure SpinConfiguration)
    (p : NormalizationProbe) {a : ℝ} (ha : 0 < a) (f : RealTest) (k : ℕ) :
    (∫ ω : TemperedField, (ω f) ^ k ∂(probeFieldLaw ν p a).toMeasure) =
      ((normalization ν p a)⁻¹) ^ k * ∫ σ, (rawMagnetization a σ f) ^ k ∂ν.toMeasure := by
  have hm : Measurable (normalizedMagnetization ν p a) :=
    (continuous_const_smul _).measurable.comp (isMagnetizationAtMesh ha).2
  rw [probeFieldLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (f := fun ω : TemperedField => (ω f) ^ k) hm.aemeasurable
      ((continuous_eval_const f).pow k).measurable.aestronglyMeasurable,
    ← integral_const_mul]
  congr 1
  funext σ
  change (((normalization ν p a)⁻¹) * rawMagnetization a σ f) ^ k = _
  exact mul_pow _ _ _

/-- The Lebowitz fourth-moment inequality in probe units has the same constant. -/
theorem FerromagneticMomentEstimates.probe_fourth {ν : ProbabilityMeasure SpinConfiguration}
    (h : FerromagneticMomentEstimates ν) (p : NormalizationProbe) {a : ℝ} (ha : 0 < a)
    (g : RealTest) (hg : ∀ x, 0 ≤ g x) :
    (∫ ω : TemperedField, (ω g) ^ 4 ∂(probeFieldLaw ν p a).toMeasure) ≤
      3 * (∫ ω : TemperedField, (ω g) ^ 2 ∂(probeFieldLaw ν p a).toMeasure) ^ 2 := by
  rw [probeFieldLaw_pow_integral ν p ha g 4, probeFieldLaw_pow_integral ν p ha g 2]
  let c : ℝ := (normalization ν p a)⁻¹
  let V : ℝ := ∫ σ, (rawMagnetization a σ g) ^ 2 ∂ν.toMeasure
  have hc : 0 ≤ c := inv_nonneg.mpr (Real.sqrt_nonneg _)
  calc
    c ^ 4 * (∫ σ, (rawMagnetization a σ g) ^ 4 ∂ν.toMeasure) ≤ c ^ 4 * (3 * V ^ 2) :=
      mul_le_mul_of_nonneg_left (h.fourth a ha g hg) (pow_nonneg hc _)
    _ = 3 * (c ^ 2 * V) ^ 2 := by ring

/-- The even-moment bound by a nonnegative Schwartz envelope also holds in probe units. -/
theorem FerromagneticMomentEstimates.probe_envelope {ν : ProbabilityMeasure SpinConfiguration}
    (h : FerromagneticMomentEstimates ν) (p : NormalizationProbe) (f : RealTest) :
    ∃ g : RealTest, (∀ x, |f x| ≤ g x) ∧ ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ a : ℝ, 0 < a →
        (∫ ω : TemperedField, (ω f) ^ (2 * k) ∂(probeFieldLaw ν p a).toMeasure) ≤
          C * (∫ ω : TemperedField, (ω g) ^ 2 ∂(probeFieldLaw ν p a).toMeasure) ^ k := by
  obtain ⟨g, hg, henvelope⟩ := h.envelope f
  refine ⟨g, hg, fun k => ?_⟩
  obtain ⟨C, hC, hbound⟩ := henvelope k
  refine ⟨C, hC, fun a ha => ?_⟩
  rw [probeFieldLaw_pow_integral ν p ha f (2 * k), probeFieldLaw_pow_integral ν p ha g 2]
  let c : ℝ := (normalization ν p a)⁻¹
  let V : ℝ := ∫ σ, (rawMagnetization a σ g) ^ 2 ∂ν.toMeasure
  have hc : 0 ≤ c := inv_nonneg.mpr (Real.sqrt_nonneg _)
  calc
    c ^ (2 * k) * (∫ σ, (rawMagnetization a σ f) ^ (2 * k) ∂ν.toMeasure) ≤
        c ^ (2 * k) * (C * V ^ k) := mul_le_mul_of_nonneg_left (hbound a ha) (pow_nonneg hc _)
    _ = C * (c ^ 2 * V) ^ k := by rw [mul_pow, ← pow_mul]; ring

end ConstructiveQFT.Model.Ising3D.ScalingLimit

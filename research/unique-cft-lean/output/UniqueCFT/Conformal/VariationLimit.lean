module

public import UniqueCFT.Conformal.VariationExpectation
import UniqueCFT.Conformal.DistributionProduct

/-! Pass the first variation through the cosine expectation. Any
vanishing sequence of symmetric differences detects the derivative.
Conversely, the characteristic Ward identity forces the quotient to
vanish along every sequence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {Δ : ℝ} {μ : FieldLaw} {f g : RealTest}

/-- The remainder of the transported test makes a negligible contribution
after division by the parameter. -/
theorem tendsto_cosine_linearization (hi : IntegrableFieldProducts μ)
    (hp : NonnegFieldPairs μ) (hf : HasCompactSupport (f : Point 2 → ℝ))
    (hg : ∀ y, g y = timeWardVariation Δ f y) :
    Tendsto (fun t : ℝ => t⁻¹ * (fieldCosine μ (timePullback Δ f t) -
      fieldCosine μ (f + t • g))) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨χ, _, herr⟩ := timePullback_linearization Δ hf hg
  let B := 1 + ∫ ω : TemperedField, (ω χ) ^ 2 ∂μ.toMeasure
  have hB : 0 < B := add_pos_of_pos_of_nonneg one_pos (integral_nonneg (fun _ => sq_nonneg _))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / 2 / B := by positivity
  filter_upwards [self_mem_nhdsWithin,
    (herr _ hδ).filter_mono nhdsWithin_le_nhds] with t ht he
  have ht' : 0 < |t| := abs_pos.mpr ht
  rw [Real.dist_eq, sub_zero, abs_mul, abs_inv, inv_mul_lt_iff₀ ht']
  calc
    _ ≤ (ε / 2 / B * |t|) * B :=
      hp.cosine_error hi (mul_pos hδ ht') (v := f + t • g) he
    _ = |t| * (ε / 2) := by field_simp
    _ < |t| * ε := mul_lt_mul_of_pos_left (half_lt_self hε) ht'

/-- The exact derivative has a negative sign since the observable is cosine. -/
theorem hasDerivAt_fieldCosine_timePullback (hi : IntegrableFieldProducts μ)
    (hp : NonnegFieldPairs μ) (hf : HasCompactSupport (f : Point 2 → ℝ))
    (hg : ∀ y, g y = timeWardVariation Δ f y) :
    HasDerivAt (fun t : ℝ => fieldCosine μ (timePullback Δ f t))
      (-(∫ ω : TemperedField, Real.sin (ω f) * ω g ∂μ.toMeasure)) 0 := by
  have h0 : timePullback Δ f 0 = f := by
    ext y
    rw [(eventually_timePullback_apply Δ hf).self_of_nhds y, timePullbackValue_zero]
  have h := (tendsto_cosine_linearization hi hp hf hg).add
    (hasDerivAt_fieldCosine_line hi f g).tendsto_slope_zero
  simpa only [hasDerivAt_iff_tendsto_slope_zero, zero_add, h0, zero_smul, add_zero, smul_eq_mul,
    ← mul_add, sub_add_sub_cancel] using h

/-- For a differentiable function the symmetric quotient has the same limit
as the ordinary difference quotient. -/
theorem tendsto_symmetric_derivative {F : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt F d 0) :
    Tendsto (fun t : ℝ => (F t - F (-t)) / (2 * t)) (𝓝[≠] 0) (𝓝 d) := by
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using
        (show Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds).neg
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact neg_ne_zero.mpr ht
  have h := hd.tendsto_slope_zero
  have ha := (h.add (h.comp hneg)).div_const 2
  rw [show (d + d) / 2 = d by ring] at ha
  apply ha.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp_apply, zero_add, smul_eq_mul, inv_neg]
  ring

/-- Full punctured limit of the observable used for lattice comparisons. -/
theorem tendsto_cosineVariation (hi : IntegrableFieldProducts μ)
    (hp : NonnegFieldPairs μ) (hf : HasCompactSupport (f : Point 2 → ℝ))
    (hg : ∀ y, g y = timeWardVariation Δ f y) :
    Tendsto (cosineVariation Δ μ f) (𝓝[≠] 0)
      (𝓝 (-(∫ ω : TemperedField, Real.sin (ω f) * ω g ∂μ.toMeasure))) :=
  tendsto_symmetric_derivative (hasDerivAt_fieldCosine_timePullback hi hp hf hg)

/-- One vanishing sequence per observable suffices. -/
theorem VanishingCosineVariation.characteristic_ward_of_pairs
    (h : VanishingCosineVariation Δ μ) (hi : IntegrableFieldProducts μ)
    (hp : NonnegFieldPairs μ) : CharacteristicTimeWard Δ μ := by
  intro f hf g hg
  obtain ⟨t, ht, ht₀, ht'⟩ := h f hf
  have ht₁ : Tendsto t atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨ht₀, Eventually.of_forall fun i => (ht i).ne'⟩
  exact neg_eq_zero.mp (tendsto_nhds_unique ((tendsto_cosineVariation hi hp hf hg).comp ht₁) ht')

/-- In the converse direction the vanishing holds for all nonzero steps
tending to zero. -/
theorem CharacteristicTimeWard.tendsto_variation (h : CharacteristicTimeWard Δ μ)
    (hi : IntegrableFieldProducts μ) (hp : NonnegFieldPairs μ)
    (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    Tendsto (cosineVariation Δ μ f) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨g, hg⟩ := exists_timeWardVariation Δ f hf
  simpa only [h f hf g hg, neg_zero] using tendsto_cosineVariation hi hp hf hg

theorem vanishingCosineVariation_iff_of_pairs (Δ : ℝ)
    (hi : IntegrableFieldProducts μ) (hp : NonnegFieldPairs μ) :
    VanishingCosineVariation Δ μ ↔ CharacteristicTimeWard Δ μ := by
  refine ⟨fun h => h.characteristic_ward_of_pairs hi hp, fun h f hf => ?_⟩
  let t (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht' : ∀ n, 0 < t n := by intro n; unfold t; positivity
  exact ⟨t, ht', ht, (h.tendsto_variation hi hp hf).comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun i => (ht' i).ne'⟩)⟩

end UniqueCFT
end

module

public import PositiveFourth.UnitOS
public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.ContinuumField

/-! Mixed moments, cumulants and OS witnesses under scalar multiplication of a field. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory OsterwalderSchraderAxiom

private theorem integral_prod_fieldLaw_smul (μ : FieldLaw) (c : ℝ)
    {ι : Type*} (f : ι → RealTest) (b : Finset ι) :
    (∫ ω : TemperedField, ∏ i ∈ b, ω (f i) ∂(μ.map (fun ω => c • ω)).toMeasure) =
      c ^ b.card * ∫ ω : TemperedField, ∏ i ∈ b, ω (f i) ∂μ.toMeasure := by
  have h : Continuous (fun ω : TemperedField => ∏ i ∈ b, ω (f i)) :=
    continuous_finsetProd _ fun i _ => continuous_eval_const (f i)
  rw [ProbabilityMeasure.toMeasure_map, integral_map
    (continuous_const_smul c).measurable.aemeasurable h.measurable.aestronglyMeasurable]
  simp only [smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    integral_const_mul]

/-- Every mixed moment is homogeneous of its arity in the field multiplier. -/
theorem mixedMoment_fieldLaw_smul (μ : FieldLaw) (c : ℝ) {n : ℕ} (f : Fin n → RealTest) :
    mixedMoment (μ.map (fun ω => c • ω)) f = c ^ n * mixedMoment μ f := by
  simpa only [mixedMoment, Finset.card_univ, Fintype.card_fin] using
    integral_prod_fieldLaw_smul μ c f Finset.univ

/-- The degrees of the blocks of each partition add to the common arity.
Thus the connected correlation has the same homogeneity as the mixed moment. -/
theorem connectedMoment_fieldLaw_smul (μ : FieldLaw) (c : ℝ) {n : ℕ} (f : Fin n → RealTest) :
    connectedMoment (μ.map (fun ω => c • ω)) f = c ^ n * connectedMoment μ f := by
  unfold connectedMoment
  split
  · exact (mul_zero _).symm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp_rw [integral_prod_fieldLaw_smul μ c f]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, π.sum_card_parts,
    Finset.card_univ, Fintype.card_fin, mul_left_comm]

/-- Integrability is preserved by the same pushforward, including in degree zero. -/
theorem integrable_prod_fieldLaw_smul {μ : FieldLaw} (c : ℝ) {n : ℕ} {f : Fin n → RealTest}
    (hi : Integrable (fun ω : TemperedField => ∏ i, ω (f i)) μ.toMeasure) :
    Integrable (fun ω : TemperedField => ∏ i, ω (f i)) (μ.map (fun ω => c • ω)).toMeasure := by
  have h : Continuous (fun ω : TemperedField => ∏ i, ω (f i)) :=
    continuous_finsetProd _ fun i _ => continuous_eval_const (f i)
  rw [ProbabilityMeasure.toMeasure_map]
  apply (integrable_map_measure h.measurable.aestronglyMeasurable
    (continuous_const_smul c).measurable.aemeasurable).2
  simpa only [Function.comp_def, smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Fin.prod_const] using hi.const_mul (c ^ n)

/-- The same compact positive-time test witnesses a positive OS norm. -/
theorem HasPositiveReflectedPairing.smul {μ : FieldLaw} (h : HasPositiveReflectedPairing μ)
    {c : ℝ} (hc : 0 < c) : HasPositiveReflectedPairing (μ.map (fun ω => c • ω)) := by
  obtain ⟨f, hf, ht, hp⟩ := h
  refine ⟨f, hf, ht, ?_⟩
  have he := mixedMoment_fieldLaw_smul μ c ![reflectTest f, f]
  simp only [mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at he
  rw [he]
  exact mul_pos (pow_pos hc _) hp

/-- Rescale the full moment distributions and their OS restrictions together. -/
theorem HasOSMoments.smul {μ : FieldLaw} (h : HasOSMoments μ) {c : ℝ} (hc : 0 < c) :
    HasOSMoments (μ.map (fun ω => c • ω)) := by
  obtain ⟨M, S, hM, hinv, hS, hg⟩ := h
  refine ⟨fun n => (c : ℂ) ^ n • M n, S.rescaleField c hc, ?_, ?_, ?_,
    S.linearGrowth_rescaleField c hc hg⟩
  · intro n f
    obtain ⟨hi, t, ht, he⟩ := hM n f
    refine ⟨integrable_prod_fieldLaw_smul c hi, t, ht, ?_⟩
    change (c : ℂ) ^ n * M n t = _
    rw [he, mixedMoment_fieldLaw_smul, Complex.ofReal_mul, Complex.ofReal_pow]
  · intro n Q v hQ f g hfg
    exact congrArg ((c : ℂ) ^ n * ·) (hinv n Q v hQ f g hfg)
  · intro n f
    exact congrArg ((c : ℂ) ^ n * ·) (hS n f)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end

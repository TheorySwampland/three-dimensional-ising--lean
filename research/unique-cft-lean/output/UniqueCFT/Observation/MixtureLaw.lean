module

public import UniqueCFT.Observation.MixtureReplica
public import UniqueCFT.Observation.FiniteDifference.Covariance

/-! A common outside record followed by two independent finite conditional
draws. The two configuration spaces and their laws need not be the same. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Mixture

open MeasureTheory

variable {X Ω Ω' : Type*} [MeasurableSpace X]
  [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype Ω'] [MeasurableSpace Ω'] [MeasurableSingletonClass Ω']

/-- Joint law of the outside record and a pair of fresh replicas. -/
def replicaLaw (ρ : Measure X) (p : X → Ω → ℝ) (q : X → Ω' → ℝ) : Measure (X × Ω × Ω') :=
  densityMeasure (ρ.prod Measure.count) (fun z => p z.1 z.2.1 * q z.1 z.2.2)

theorem measurable_eval (p : X → Ω → ℝ) (mp : ∀ i, Measurable fun x => p x i) :
    Measurable fun z : X × Ω => p z.1 z.2 := by
  classical
  have h : (fun z : X × Ω => p z.1 z.2) =
      fun z => ∑ i, if z.2 = i then p z.1 i else 0 := by
    funext z
    simp
  rw [h]
  exact Finset.measurable_fun_sum _ fun i _ =>
    Measurable.ite (measurable_snd (measurableSet_singleton i))
      ((mp i).comp measurable_fst) measurable_const

variable (ρ : Measure X) (p : X → Ω → ℝ) (q : X → Ω' → ℝ)
  (mp : ∀ i, Measurable fun x => p x i) (hp : ∀ x i, 0 ≤ p x i)
  (hp1 : ∀ x, ∑ i, p x i = 1)
  (mq : ∀ j, Measurable fun x => q x j) (hq : ∀ x j, 0 ≤ q x j)
  (hq1 : ∀ x, ∑ j, q x j = 1)

include mp mq in
theorem measurable_pairWeight :
    Measurable fun z : X × Ω × Ω' => p z.1 z.2.1 * q z.1 z.2.2 :=
  ((measurable_eval p mp).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
    ((measurable_eval q mq).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

include mp hp mq hq

theorem integrable_replicaLaw_weight_iff (f : X × Ω × Ω' → ℝ) :
    Integrable f (replicaLaw ρ p q) ↔
      Integrable (fun z : X × Ω × Ω' => p z.1 z.2.1 * q z.1 z.2.2 * f z)
        (ρ.prod Measure.count) := by
  rw [replicaLaw, densityMeasure, integrable_withDensity_iff_integrable_smul₀'
    (measurable_pairWeight p q mp mq).aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  exact Filter.Eventually.of_forall fun z => by
    simp only [ENNReal.toReal_ofReal (mul_nonneg (hp _ _) (hq _ _)), smul_eq_mul]

theorem integrable_replicaLaw_iff (f : X × Ω × Ω' → ℝ) (hf : Measurable f) :
    Integrable f (replicaLaw ρ p q) ↔
      Integrable (fun x => ∑ i, ∑ j, p x i * q x j * ‖f (x, i, j)‖) ρ := by
  rw [integrable_replicaLaw_weight_iff ρ p q mp hp mq hq,
    integrable_prod_iff (f := fun z : X × Ω × Ω' => p z.1 z.2.1 * q z.1 z.2.2 * f z)
      ((measurable_pairWeight p q mp mq).mul hf).aestronglyMeasurable]
  have h : ∀ᵐ x ∂ρ, Integrable
      (fun ij : Ω × Ω' => p x ij.1 * q x ij.2 * f (x, ij)) Measure.count :=
    Filter.Eventually.of_forall fun _ => Integrable.of_finite
  rw [and_iff_right h]
  simp only [integral_count, Fintype.sum_prod_type, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (hp _ _), abs_of_nonneg (hq _ _)]

variable [IsProbabilityMeasure ρ]

theorem integral_replicaLaw (f : X × Ω × Ω' → ℝ) (hf : Integrable f (replicaLaw ρ p q)) :
    (∫ z, f z ∂replicaLaw ρ p q) = ∫ x, ∑ i, ∑ j, p x i * q x j * f (x, i, j) ∂ρ := by
  have hi := (integrable_replicaLaw_weight_iff ρ p q mp hp mq hq f).mp hf
  rw [replicaLaw, densityMeasure, integral_withDensity_eq_integral_toReal_smul₀
    (measurable_pairWeight p q mp mq).aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (mul_nonneg (hp _ _) (hq _ _)), smul_eq_mul]
  rw [integral_prod _ hi]
  simp only [integral_count, Fintype.sum_prod_type]

include hp1 hq1 in
theorem isProbabilityMeasure_replicaLaw :
    IsProbabilityMeasure (replicaLaw ρ p q) := by
  let W : X × Ω × Ω' → ℝ := fun z => p z.1 z.2.1 * q z.1 z.2.2
  have hW : ∀ z, 0 ≤ W z := fun z => mul_nonneg (hp _ _) (hq _ _)
  have hW1 (z : X × Ω × Ω') : W z ≤ 1 := by
    have h₁ := (Finset.single_le_sum (fun i _ => hp z.1 i)
      (Finset.mem_univ z.2.1)).trans_eq (hp1 z.1)
    have h₂ := (Finset.single_le_sum (fun j _ => hq z.1 j)
      (Finset.mem_univ z.2.2)).trans_eq (hq1 z.1)
    exact (mul_le_of_le_one_right (hp _ _) h₂).trans h₁
  have hi : Integrable W (ρ.prod Measure.count) := by
    refine Integrable.of_bound (measurable_pairWeight p q mp mq).aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hW z)]
      exact hW1 z
  constructor
  rw [replicaLaw, densityMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hW),
    integral_prod _ hi]
  simp only [W, integral_count, Fintype.sum_prod_type, ← Finset.sum_mul_sum, hp1, hq1,
    one_mul, integral_const, probReal_univ, one_smul, ENNReal.ofReal_one]

end UniqueCFT.Observation.Mixture
end

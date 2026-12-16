module

public import UniqueCFT.Observation.Overlap.Product
public import UniqueCFT.Observation.MixtureLaw

/-! Collision estimate for finite signals with a common exterior record.
The averaging law of the spins can depend measurably on that record.
Each window requires exponential moments only for its own signed overlap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open MeasureTheory Observation.Mixture

variable {B Ω X : Type*} [MeasurableSpace B] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [MeasurableSpace X]
    {ρ : Measure B} [IsProbabilityMeasure ρ] {m : ℕ} {κ : Fin m → Measure X}
    [∀ i, SigmaFinite (κ i)] {ξ : Ω → X → ℝ} {p A : B → Ω → ℝ}
    {a K : ℝ} {c : Fin m → ℝ}

/-- Joint evaluation of a table on two finite replicas is measurable,
independently of the exterior record. -/
theorem measurable_pair (f : Ω → Ω → ℝ) :
    Measurable (fun z : B × Ω × Ω => f z.2.1 z.2.2) :=
  (measurable_of_finite (fun y : Ω × Ω => f y.1 y.2)).comp measurable_snd

/-- A single finite model has bounded overlaps. The bound from this
lemma need not be uniform in the mesh. -/
theorem integrable_pair {μ : Measure (B × Ω × Ω)} [IsFiniteMeasure μ] (f : Ω → Ω → ℝ) :
    Integrable (fun z => f z.2.1 z.2.2) μ := by
  obtain ⟨M, hM⟩ := (Set.finite_range (fun y : Ω × Ω => ‖f y.1 y.2‖)).bddAbove
  exact Integrable.of_bound (measurable_pair f).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun z => hM ⟨z.2, rfl⟩)

/-- Removing a bounded observable leaves the expectation of the product
of the absolute overlaps. This reduction does not require exponential
moments uniform over a family of models. -/
theorem weightedMoment_sq_le_replica (mp : ∀ s, Measurable (fun b => p b s))
    (hp : ∀ b s, 0 ≤ p b s) (hp1 : ∀ b, ∑ s, p b s = 1)
    (mA : ∀ s, Measurable (fun b => A b s)) (hA : ∀ b s, |A b s| ≤ a)
    (hξ : ∀ i s t, Integrable (fun y => ξ s y * ξ t y) (κ i)) :
    Integrable (fun b => ∫ x, weightedMoment (p b) (A b) ξ x ^ 2 ∂Measure.pi κ) ρ ∧
    (∫ b, ∫ x, weightedMoment (p b) (A b) ξ x ^ 2 ∂Measure.pi κ ∂ρ) ≤
      a ^ 2 * ∫ z, ∏ i, |windowProduct (κ i) ξ z.2.1 z.2.2| ∂replicaLaw ρ p p := by
  let := isProbabilityMeasure_replicaLaw ρ p p mp hp hp1 mp hp hp1
  let o (i : Fin m) (z : B × Ω × Ω) := windowProduct (κ i) ξ z.2.1 z.2.2
  have mo (i : Fin m) : Measurable (o i) := measurable_pair _
  have hi : Integrable (fun z => ∏ i, |o i z|) (replicaLaw ρ p p) :=
    integrable_pair (fun s t => ∏ i, |windowProduct (κ i) ξ s t|)
  let F (z : B × Ω × Ω) := ∏ i, |o i z|
  have hF : Measurable F := by unfold F; fun_prop
  have hF0 (z) : 0 ≤ F z := Finset.prod_nonneg (fun _ _ => abs_nonneg _)
  have hu : Integrable (fun b => a ^ 2 * ∑ s, ∑ t, p b s * p b t * F (b, s, t)) ρ := by
    have ht := (integrable_replicaLaw_iff ρ p p mp hp mp hp F hF).mp hi
    simp only [Real.norm_eq_abs, abs_of_nonneg (hF0 _)] at ht
    exact ht.const_mul _
  have hle (b) : (∫ x, weightedMoment (p b) (A b) ξ x ^ 2 ∂Measure.pi κ) ≤
      a ^ 2 * ∑ s, ∑ t, p b s * p b t * F (b, s, t) :=
    integral_weightedMoment_sq_le (hp b) (hA b) hξ
  have hl : Integrable (fun b =>
      ∫ x, weightedMoment (p b) (A b) ξ x ^ 2 ∂Measure.pi κ) ρ := by
    apply hu.mono_nonneg
    · apply Measurable.aestronglyMeasurable
      simp_rw [fun b => (integral_weightedMoment_sq (p b) (A b) hξ).2]
      fun_prop
    · exact Filter.Eventually.of_forall fun _ => integral_nonneg (fun _ => sq_nonneg _)
    · exact Filter.Eventually.of_forall hle
  refine ⟨hl, (integral_mono hl hu hle).trans ?_⟩
  rw [integral_const_mul, ← integral_replicaLaw ρ p p mp hp mp hp F hi]

/-- The L² estimate as an integral over the exterior of a product-window
integral. In the proof all location variables are integrated before using
the exponential moment hypothesis. -/
theorem collision_estimate (mp : ∀ s, Measurable (fun b => p b s))
    (hp : ∀ b s, 0 ≤ p b s) (hp1 : ∀ b, ∑ s, p b s = 1)
    (mA : ∀ s, Measurable (fun b => A b s)) (hA : ∀ b s, |A b s| ≤ a)
    (hξ : ∀ i s t, Integrable (fun y => ξ s y * ξ t y) (κ i))
    (hc : ∀ i, 0 < c i) (hK : 1 ≤ K)
    (hpos : ∀ i, (∫ z, Real.exp (c i * windowProduct (κ i) ξ z.2.1 z.2.2)
      ∂replicaLaw ρ p p) ≤ K)
    (hneg : ∀ i, (∫ z, Real.exp (-(c i * windowProduct (κ i) ξ z.2.1 z.2.2))
      ∂replicaLaw ρ p p) ≤ K) :
    Integrable (fun b => ∫ x, weightedMoment (p b) (A b) ξ x ^ 2 ∂Measure.pi κ) ρ ∧
    (∫ b, ∫ x, weightedMoment (p b) (A b) ξ x ^ 2 ∂Measure.pi κ ∂ρ) ≤
      2 * K * a ^ 2 * (m.factorial : ℝ) * ∏ i, (c i)⁻¹ := by
  let := isProbabilityMeasure_replicaLaw ρ p p mp hp hp1 mp hp hp1
  let o (i : Fin m) (z : B × Ω × Ω) := windowProduct (κ i) ξ z.2.1 z.2.2
  have mo (i : Fin m) : Measurable (o i) := measurable_pair _
  obtain ⟨_, hb⟩ := abs_product_expectation (μ := replicaLaw ρ p p) hc hK mo
    (fun i => ⟨integrable_pair (fun s t => Real.exp (c i * windowProduct (κ i) ξ s t)),
      hpos i⟩)
    (fun i => ⟨integrable_pair (fun s t => Real.exp (-(c i * windowProduct (κ i) ξ s t))),
      hneg i⟩)
  obtain ⟨hi, hl⟩ := weightedMoment_sq_le_replica (ρ := ρ) mp hp hp1 mA hA hξ
  refine ⟨hi, hl.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hb (sq_nonneg a)).trans_eq (by ring)

/-- The bound from the collision estimate without its integrability output. -/
theorem collision_bound (mp : ∀ s, Measurable (fun b => p b s))
    (hp : ∀ b s, 0 ≤ p b s) (hp1 : ∀ b, ∑ s, p b s = 1)
    (mA : ∀ s, Measurable (fun b => A b s)) (hA : ∀ b s, |A b s| ≤ a)
    (hξ : ∀ i s t, Integrable (fun y => ξ s y * ξ t y) (κ i))
    (hc : ∀ i, 0 < c i) (hK : 1 ≤ K)
    (hpos : ∀ i, (∫ z, Real.exp (c i * windowProduct (κ i) ξ z.2.1 z.2.2)
      ∂replicaLaw ρ p p) ≤ K)
    (hneg : ∀ i, (∫ z, Real.exp (-(c i * windowProduct (κ i) ξ z.2.1 z.2.2))
      ∂replicaLaw ρ p p) ≤ K) :
    (∫ b, ∫ x, weightedMoment (p b) (A b) ξ x ^ 2 ∂Measure.pi κ ∂ρ) ≤
      2 * K * a ^ 2 * (m.factorial : ℝ) * ∏ i, (c i)⁻¹ :=
  (collision_estimate mp hp hp1 mA hA hξ hc hK hpos hneg).2

end UniqueCFT.Overlap
end

module

public import UniqueCFT.Observation.Overlap.Joint
public import UniqueCFT.Observation.Overlap.Second

/-! A distinguished window can shrink to a boundary layer. The cost of
all remaining windows depends on their exponential moments, while the
first window is controlled only through an averaged two-point estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open MeasureTheory Observation.Mixture

variable {B Ω X : Type*} [MeasurableSpace B] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [MeasurableSpace X]
    {ρ : Measure B} [IsProbabilityMeasure ρ] {m : ℕ} {κ : Fin (m + 1) → Measure X}
    [∀ i, SigmaFinite (κ i)] {ξ : Ω → X → ℝ} {p A : B → Ω → ℝ}
    {a K : ℝ} {c : Fin m → ℝ}

variable (mp : ∀ s, Measurable (fun b => p b s))
    (hp : ∀ b s, 0 ≤ p b s) (hp1 : ∀ b, ∑ s, p b s = 1)

include mp hp hp1

/-- Any one coordinate may be exceptional. The remaining labels are
ordered through the standard embedding that skips this coordinate. -/
theorem collision_with_distinguished (j : Fin (m + 1))
    (mA : ∀ s, Measurable (fun b => A b s)) (hA : ∀ b s, |A b s| ≤ a)
    (hξ : ∀ i s t, Integrable (fun y => ξ s y * ξ t y) (κ i))
    (hc : ∀ i, 0 < c i) (hK : 1 ≤ K)
    (hpos : ∀ i, (∫ z, Real.exp (c i * windowProduct (κ (j.succAbove i)) ξ z.2.1 z.2.2)
      ∂replicaLaw ρ p p) ≤ K)
    (hneg : ∀ i, (∫ z, Real.exp (-(c i * windowProduct (κ (j.succAbove i)) ξ z.2.1 z.2.2))
      ∂replicaLaw ρ p p) ≤ K) :
    (∫ b, ∫ x, weightedMoment (p b) (A b) ξ x ^ 2 ∂Measure.pi κ ∂ρ) ≤
      a ^ 2 * (Real.sqrt (∫ z, windowProduct (κ j) ξ z.2.1 z.2.2 ^ 2
        ∂replicaLaw ρ p p) * Real.sqrt (squareCost K c)) := by
  let := isProbabilityMeasure_replicaLaw ρ p p mp hp hp1 mp hp hp1
  let u (z : B × Ω × Ω) := windowProduct (κ j) ξ z.2.1 z.2.2
  let o (i : Fin m) (z : B × Ω × Ω) := windowProduct (κ (j.succAbove i)) ξ z.2.1 z.2.2
  have hu : MemLp u 2 (replicaLaw ρ p p) := by
    apply (memLp_two_iff_integrable_sq
      (measurable_pair (windowProduct (κ j) ξ)).aestronglyMeasurable).mpr
    exact integrable_pair (fun s t => windowProduct (κ j) ξ s t ^ 2)
  have ho (i : Fin m) : Measurable (o i) := measurable_pair _
  have h := (abs_product_with_one hu hc hK ho
    (fun i => ⟨integrable_pair (fun s t => Real.exp (c i * windowProduct (κ (j.succAbove i)) ξ s t)),
      hpos i⟩)
    (fun i => ⟨integrable_pair (fun s t => Real.exp (-(c i * windowProduct (κ (j.succAbove i)) ξ s t))),
      hneg i⟩)).2
  apply (weightedMoment_sq_le_replica (ρ := ρ) mp hp hp1 mA hA hξ).2.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg a)
  simp_rw [Fin.prod_univ_succAbove _ j]
  exact h

/-- The first coordinate is exceptional. All other coordinates can be
paid for uniformly in the choice of the first window. -/
theorem collision_with_one
    (mA : ∀ s, Measurable (fun b => A b s)) (hA : ∀ b s, |A b s| ≤ a)
    (hξ : ∀ i s t, Integrable (fun y => ξ s y * ξ t y) (κ i))
    (hc : ∀ i, 0 < c i) (hK : 1 ≤ K)
    (hpos : ∀ i, (∫ z, Real.exp (c i * windowProduct (κ i.succ) ξ z.2.1 z.2.2)
      ∂replicaLaw ρ p p) ≤ K)
    (hneg : ∀ i, (∫ z, Real.exp (-(c i * windowProduct (κ i.succ) ξ z.2.1 z.2.2))
      ∂replicaLaw ρ p p) ≤ K) :
    (∫ b, ∫ x, weightedMoment (p b) (A b) ξ x ^ 2 ∂Measure.pi κ ∂ρ) ≤
      a ^ 2 * (Real.sqrt (∫ z, windowProduct (κ 0) ξ z.2.1 z.2.2 ^ 2
        ∂replicaLaw ρ p p) * Real.sqrt (squareCost K c)) := by
  apply collision_with_distinguished mp hp hp1 0 mA hA hξ hc hK
  · simpa using hpos
  · simpa using hneg

/-- An averaged two-point square envelope on the exceptional window
suffices. It need not hold for each fixed exterior record. -/
theorem collision_of_pair_majorant
    (mA : ∀ s, Measurable (fun b => A b s)) (hA : ∀ b s, |A b s| ≤ a)
    (mξ : ∀ s, Measurable (ξ s))
    (hξ : ∀ i s t, Integrable (fun y => ξ s y * ξ t y) (κ i))
    (hc : ∀ i, 0 < c i) (hK : 1 ≤ K)
    (hpos : ∀ i, (∫ z, Real.exp (c i * windowProduct (κ i.succ) ξ z.2.1 z.2.2)
      ∂replicaLaw ρ p p) ≤ K)
    (hneg : ∀ i, (∫ z, Real.exp (-(c i * windowProduct (κ i.succ) ξ z.2.1 z.2.2))
      ∂replicaLaw ρ p p) ≤ K)
    {q : (Fin 2 → X) → ℝ} (hq : Integrable q (Measure.pi (fun _ => κ 0)))
    (hpair : ∀ᵐ x ∂Measure.pi (fun _ => κ 0),
      (∫ b, weightedMoment (p b) (fun _ => 1) ξ x ^ 2 ∂ρ) ≤ q x) :
    (∫ b, ∫ x, weightedMoment (p b) (A b) ξ x ^ 2 ∂Measure.pi κ ∂ρ) ≤
      a ^ 2 * (Real.sqrt (∫ x, q x ∂Measure.pi (fun _ => κ 0)) *
        Real.sqrt (squareCost K c)) := by
  apply (collision_with_one mp hp hp1 mA hA hξ hc hK hpos hneg).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg a)
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  rw [overlap_second_eq mp hp hp1 mξ (hξ 0)]
  exact integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) hq hpair

end UniqueCFT.Overlap
end

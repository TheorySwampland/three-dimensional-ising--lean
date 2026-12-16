module

public import UniqueCFT.Observation.Overlap.Collision

/-! Joint integrals of the exterior record and the insertion positions.
They permit restricting to any collection of configurations before the
replica calculation, or averaging the exterior after the positions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open MeasureTheory Observation.Mixture

variable {B Ω X : Type*} [MeasurableSpace B] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [MeasurableSpace X]
    {ρ : Measure B} [IsProbabilityMeasure ρ] {m : ℕ} {κ : Fin m → Measure X}
    [∀ i, SigmaFinite (κ i)] {ξ : Ω → X → ℝ} {p A : B → Ω → ℝ}
    {a : ℝ}

variable (mp : ∀ s, Measurable (fun b => p b s))
    (hp : ∀ b s, 0 ≤ p b s) (hp1 : ∀ b, ∑ s, p b s = 1)
    (mA : ∀ s, Measurable (fun b => A b s)) (hA : ∀ b s, |A b s| ≤ a)
    (mξ : ∀ s, Measurable (ξ s))
    (hξ : ∀ i s t, Integrable (fun y => ξ s y * ξ t y) (κ i))

include mp hp hp1 mA hA mξ hξ

/-- Joint square integrability needs no uniform exponential bound. -/
theorem integrable_weightedMoment_sq :
    Integrable (fun z => weightedMoment (p z.1) (A z.1) ξ z.2 ^ 2)
      (ρ.prod (Measure.pi κ)) := by
  have hi := (weightedMoment_sq_le_replica (ρ := ρ) mp hp hp1 mA hA hξ).1
  have hm : Measurable (fun z : B × (Fin m → X) =>
      weightedMoment (p z.1) (A z.1) ξ z.2 ^ 2) := by
    unfold weightedMoment
    fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall fun b =>
    (integral_weightedMoment_sq (p b) (A b) hξ).1, ?_⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))] using hi

/-- Nonnegative enlargement must precede the expansion into replicas,
whose integrands need not have a sign. -/
theorem weightedMoment_sq_on_le (S : Set (B × (Fin m → X))) :
    (∫ z in S, weightedMoment (p z.1) (A z.1) ξ z.2 ^ 2 ∂ρ.prod (Measure.pi κ)) ≤
      ∫ b, ∫ x, weightedMoment (p b) (A b) ξ x ^ 2 ∂Measure.pi κ ∂ρ := by
  have hi := integrable_weightedMoment_sq (ρ := ρ) mp hp hp1 mA hA mξ hξ
  exact (setIntegral_le_integral hi (s := S) (Filter.Eventually.of_forall fun _ =>
    sq_nonneg _)).trans_eq (integral_prod _ hi)

omit mA hA hξ in
/-- The second moment of a single signed overlap is the integral of
the averaged square of the conditional two-point function. -/
theorem overlap_second_eq {ν : Measure X} [SigmaFinite ν]
    (hν : ∀ s t, Integrable (fun y => ξ s y * ξ t y) ν) :
    (∫ z, windowProduct ν ξ z.2.1 z.2.2 ^ 2 ∂replicaLaw ρ p p) =
      ∫ x : Fin 2 → X, ∫ b, weightedMoment (p b) (fun _ => 1) ξ x ^ 2 ∂ρ
        ∂Measure.pi (fun _ => ν) := by
  let := isProbabilityMeasure_replicaLaw ρ p p mp hp hp1 mp hp hp1
  have hu := integrable_weightedMoment_sq (ρ := ρ) (κ := fun _ : Fin 2 => ν)
    (A := fun _ _ => 1) (a := 1) mp hp hp1 (fun _ => measurable_const)
    (fun _ _ => le_of_eq abs_one) mξ (fun _ => hν)
  have ht := integral_integral_swap (f := fun b (x : Fin 2 → X) =>
    weightedMoment (p b) (fun _ => 1) ξ x ^ 2) hu
  rw [← ht, integral_replicaLaw ρ p p mp hp mp hp _
    (integrable_pair (fun s t => windowProduct ν ξ s t ^ 2))]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun b => ?_
  dsimp only
  rw [(integral_weightedMoment_sq (κ := fun _ : Fin 2 => ν) (p b) (fun _ => 1)
    (fun _ => hν)).2]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_mul]

end UniqueCFT.Overlap
end

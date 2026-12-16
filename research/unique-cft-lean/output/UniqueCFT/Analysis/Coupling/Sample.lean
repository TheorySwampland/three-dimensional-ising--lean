module

public import UniqueCFT.Analysis.Coupling.Finite

/-!
# Realizing the label coupling with one uniform variable

The first marginal is unchanged and its space can be arbitrary. Only
the second marginal is sampled from a unit interval, so only its state
space must be standard Borel.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open MeasureTheory Set
open scoped ENNReal unitInterval

variable {X Y J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype J]
    [Nonempty Y] [StandardBorelSpace Y]
    {q : X → J} {r : Y → J} (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The sample has exactly the requested law. The sole possible failure
is disagreement of the finite labels. -/
theorem exists_sample (hq : Measurable q) (hr : Measurable r)
    {c : ℝ≥0∞} (hc : 0 < c) (hc' : c ≤ 1)
    (h : ∀ i, c * μ (part q i) ≤ ν (part r i)) :
    ∃ f : X × I → Y, MeasurePreserving f (μ.prod volume) ν ∧
      (μ.prod volume) {z | r (f z) ≠ q z.1} ≤ 1 - c := by
  obtain ⟨B, hB, hsum, herr⟩ := exists_label_measures μ ν hq hr hc hc' h
  choose g hg hm using fun i => @Measure.exists_measurable_map_eq Y _ _ _ (B i) (hB i)
  let f : X × I → Y := fun z => g (q z.1) z.2
  have hf : Measurable f := by
    have h₁ : Measurable (fun z : I × J => g z.2 z.1) :=
      measurable_from_prod_countable_left hg
    exact h₁.comp (measurable_snd.prodMk (hq.comp measurable_fst))
  refine ⟨f, ⟨hf, ?_⟩, ?_⟩
  · ext1 A hA
    rw [Measure.map_apply hf hA, Measure.prod_apply (hf hA)]
    refine Eq.trans ?_ ((lintegral_label μ hq (fun i => B i A)).trans (hsum A))
    apply lintegral_congr
    intro x
    change volume (g (q x) ⁻¹' A) = B (q x) A
    rw [← Measure.map_apply (hg _) hA, hm]
  · have he : MeasurableSet {z : X × I | r (f z) ≠ q z.1} :=
      (measurableSet_eq_fun (hr.comp hf) (hq.comp measurable_fst)).compl
    rw [Measure.prod_apply he]
    let e i := B i (part r i)ᶜ
    have eq x : volume (Prod.mk x ⁻¹' {z : X × I | r (f z) ≠ q z.1}) = e (q x) := by
      change volume (g (q x) ⁻¹' (part r (q x))ᶜ) = B (q x) _
      rw [← Measure.map_apply (hg _) (measurableSet_part hr _).compl, hm]
    simp_rw [eq]
    rw [lintegral_label μ hq e]
    have ht : (∑ i, μ (part q i) * (1 - c)) = 1 - c := by
      rw [← Finset.sum_mul, mass_sum μ hq, measure_univ, one_mul]
    refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) ht.le
    by_cases hi : μ (part q i) = 0
    · simp [hi]
    · exact mul_le_mul_right (herr i hi) _

end UniqueCFT.Coupling

end

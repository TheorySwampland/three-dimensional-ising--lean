module

public import UniqueCFT.Lattice.Report.Condition

/-! Finite cylinder averages of a conditional table. A conditioning box
can always be enlarged in the defining integral, without specifying
probabilities for individual infinite configurations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical

variable {I A : Type*} {s t : Finset I} {f : (I → A) → ℝ}

theorem Reads.factor [Nonempty A] (hf : Reads s f) : ∃ g : (↥s → A) → ℝ, f = g ∘ s.restrict := by
  refine ⟨fun x => f (fun i => if hi : i ∈ s then x ⟨i, hi⟩ else Classical.arbitrary A), ?_⟩
  funext x
  exact hf _ _ fun i hi => by simp [hi]

theorem Reads.continuous [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    (hf : Reads s f) : Continuous f := by
  obtain ⟨g, rfl⟩ := hf.factor
  exact continuous_of_discreteTopology.comp (Finset.continuous_restrict _)

theorem Reads.measurable [Nonempty A] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (hf : Reads s f) : Measurable f := by
  obtain ⟨g, rfl⟩ := hf.factor
  exact (measurable_of_finite g).comp (Finset.measurable_restrict _)

variable [Fintype A]

theorem reads_conditioned (K : I → Instrument A) (ν : ProbabilityMeasure SpinConfiguration)
    (s : Finset I) (i : I) (b : A) :
    Reads s (fun a => (Instrument.conditioned K ν s a (K i)).mass b) := by
  intro x y h
  have he : Instrument.likelihood K s x = Instrument.likelihood K s y := by
    funext σ
    exact Finset.prod_congr rfl fun j hj => congrArg ((K j).kernel σ).mass (h j hj)
  simp only [Instrument.conditioned, he]

variable [MeasurableSpace A] [MeasurableSingletonClass A]

omit [Fintype A] in
theorem measurable_record (s : Finset I) (a : I → A) : MeasurableSet (record s a) := by
  rw [record_eq_cylinder, cylinder]
  exact (measurableSet_singleton _).preimage (Finset.measurable_restrict s)

omit [Fintype A] in
theorem measurable_letter (i : I) (b : A) : MeasurableSet {x : I → A | x i = b} :=
  (measurableSet_singleton b).preimage (measurable_pi_apply i)

omit [Fintype A] in
private theorem integral_partition {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    [MeasurableSingletonClass D] [Fintype D] {μ : Measure Ω} {f : Ω → ℝ} (hf : Integrable f μ)
    {q : Ω → D} (hq : Measurable q) (S : Set Ω) :
    (∫ x in S, f x ∂μ) = ∑ a, ∫ x in S ∩ q ⁻¹' {a}, f x ∂μ := by
  have hm (a : D) := (measurableSet_singleton a).preimage hq
  calc
    _ = ∫ x in S, ∑ a, (q ⁻¹' {a}).indicator f x ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      simp [Set.indicator]
    _ = _ := by
      rw [integral_finsetSum Finset.univ (fun a _ => (hf.indicator (hm a)).integrableOn)]
      exact Finset.sum_congr rfl fun a _ => setIntegral_indicator (hm a)

/-- Extend agreement on every observed atom to any event determined by
the same finite coordinates. -/
theorem integral_eq_of_records {μ : Measure (I → A)} {g : (I → A) → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ a, (∫ x in record t a, f x ∂μ) = ∫ x in record t a, g x ∂μ)
    {E : Set (I → A)} (he : ∀ a b : I → A, (∀ j ∈ t, a j = b j) → a ∈ E → b ∈ E) :
    (∫ x in E, f x ∂μ) = ∫ x in E, g x ∂μ := by
  have hm : Measurable (t.restrict (π := fun _ => A)) := Finset.measurable_restrict _
  rw [integral_partition hf hm, integral_partition hg hm]
  apply Finset.sum_congr rfl
  intro y _
  rcases (E ∩ t.restrict ⁻¹' {y}).eq_empty_or_nonempty with h₀ | ⟨a, ha, hay⟩
  · simp [h₀]
  change t.restrict a = y at hay
  subst y
  have heq : E ∩ t.restrict ⁻¹' {t.restrict a} = record t a := by
    ext x
    constructor
    · exact fun hx j hj => congrFun (show t.restrict x = t.restrict a from hx.2) ⟨j, hj⟩
    · exact fun hx => ⟨he a x (fun j hj => (hx j hj).symm) ha,
        funext fun j : ↥t => hx j.val j.property⟩
  rw [heq]
  exact h a

namespace Instrument

variable (K : I → Instrument A) (ν : ProbabilityMeasure SpinConfiguration) {i : I} (b : A)

theorem conditioned_integrable (s : Finset I) (i : I) :
    Integrable (fun x => (conditioned K ν s x (K i)).mass b) (table K ν) := by
  have := ((K i).kernel (fun _ => false)).nonempty
  apply Integrable.of_bound (reads_conditioned K ν s i b).measurable.aestronglyMeasurable 1
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_pos (Law.positive _ _)]
  exact Law.le_one _ _

/-- A finite-box Bayes identity tested against any smaller exterior event. -/
theorem conditioned_integral (hi : i ∉ t)
    {E : Set (I → A)} (he : ∀ a a' : I → A, (∀ j ∈ t, a j = a' j) → a ∈ E → a' ∈ E) :
    (∫ x in E, (conditioned K ν t x (K i)).mass b ∂table K ν) =
      ∫ x in E, {a : I → A | a i = b}.indicator (fun _ => (1 : ℝ)) x ∂table K ν := by
  refine integral_eq_of_records (t := t) (conditioned_integrable K ν b t i)
    ((integrable_const _).indicator (measurable_letter i b)) ?_ he
  intro a
  have hh := reads_conditioned K ν t i b
  rw [setIntegral_congr_fun (measurable_record t a)
    (g := fun _ => (conditioned K ν t a (K i)).mass b) (fun x hx => hh x a hx),
    setIntegral_const, smul_eq_mul, conditioned_eq_ratio K ν t a hi b,
    mul_div_cancel₀ _ (table_record_pos K ν t a).ne',
    setIntegral_indicator (measurable_letter i b), setIntegral_const, smul_eq_mul, mul_one]

end Instrument
end UniqueCFT.Report
end

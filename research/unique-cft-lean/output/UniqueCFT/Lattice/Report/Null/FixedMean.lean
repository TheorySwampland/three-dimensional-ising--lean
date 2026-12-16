module

public import UniqueCFT.Lattice.Report.Null.Invisible
public import UniqueCFT.Lattice.Report.Null.Reverse

/-! Finite exterior observations of a full report law. The mean is
normalized by the true probability of the prescribed record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D MeasureTheory Instrument Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : Measure (Site → A)} {Q : Site → (Site → A) → Law A}
    {f : (Site → A) → ℝ} {O S : Finset Site} {x : Site → A} {a : A}

def fixedMean (μ : Measure (Site → A)) (O : Finset Site) (x : Site → A)
    (f : (Site → A) → ℝ) :=
  (∫ y in record O x, f y ∂μ) / μ.real (record O x)

structure Lawful (μ : Measure (Site → A)) (Q : Site → (Site → A) → Law A) (a : A) : Prop where
  continuous : ∀ i b, Continuous (fun x => (Q i x).mass b)
  pairing : ∀ (S O : Finset Site), Disjoint O S → ∀ (x : Site → A) (f : (Site → A) → ℝ),
    Continuous f → fixedMean μ O x (resample Q a S f) = fixedMean μ O x f

variable [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

omit [Fintype A] [MeasurableSingletonClass A] in
theorem record_pos (μ : Measure (Site → A)) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (O : Finset Site) (x : Site → A) : 0 < μ.real (record O x) := by
  have ho : IsOpen (record O x) := by
    rw [record_eq_cylinder,cylinder]
    exact (isOpen_discrete _).preimage (Finset.continuous_restrict O)
  exact ENNReal.toReal_pos (ho.measure_pos μ ⟨x,fun _ _ => rfl⟩).ne' (measure_ne_top _ _)

omit [Fintype A] [MeasurableSingletonClass A] in
theorem fixedMean_bound {C : ℝ} (h : ∀ y ∈ record O x, |f y| ≤ C) :
    |fixedMean μ O x f| ≤ C := by
  have hp := record_pos μ O x
  rw [fixedMean,abs_div,abs_of_pos hp,div_le_iff₀ hp,← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
    (fun y hy => by rw [Real.norm_eq_abs]; exact h y hy)

omit [μ.IsOpenPosMeasure] in
theorem integrable_reading (μ : Measure (Site → A)) [IsFiniteMeasure μ] (hf : Continuous f) :
    Integrable f μ := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.measurable.aestronglyMeasurable C
    (.of_forall fun x => hC _ (Set.mem_univ x))

theorem fixedMean_gap (hf : Continuous f) {C z : ℝ}
    (h : ∀ y ∈ record O x, |f y-z| ≤ C) :
    |fixedMean μ O x f-z| ≤ C := by
  have hp := record_pos μ O x
  have he := fixedMean_bound (μ := μ) (f := fun y => f y-z) h
  rw [fixedMean,integral_sub (integrable_reading μ hf).integrableOn (integrable_const z),
    setIntegral_const,smul_eq_mul,sub_div,mul_div_cancel_left₀ _ hp.ne'] at he
  exact he

end UniqueCFT.Report.Null
end

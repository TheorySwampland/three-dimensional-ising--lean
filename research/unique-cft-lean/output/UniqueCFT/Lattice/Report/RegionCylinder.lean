module

public import UniqueCFT.Lattice.Report.BlockVersion

/-! For a finite region, the normalized formula is the actual
conditional probability on the table, first with finitely many exterior
letters revealed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical

variable {I A : Type} {s t : Finset I}

/-- The interior atom leaves the whole complement unspecified. -/
def atom (s : Finset I) (y : ↥s → A) : Set (I → A) := {x | s.restrict x = y}

theorem measurable_atom [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (y : ↥s → A) : MeasurableSet (atom s y) :=
  (measurableSet_singleton y).preimage (Finset.measurable_restrict s)

namespace Instrument

variable [DecidableEq I]

theorem record_atom (hd : Disjoint t s) (a : I → A) (y : ↥s → A) :
    record t a ∩ atom s y = record (t ∪ s) (overwrite s a y) := by
  ext x
  constructor
  · rintro ⟨hx, hy⟩ j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · simp [overwrite, Finset.disjoint_left.mp hd hj, hx j hj]
    · exact (congrFun (show s.restrict x = y from hy) ⟨j,hj⟩).trans
        (overwrite_val _ _ ⟨j,hj⟩).symm
  · intro hx
    constructor
    · intro j hj
      simpa only [overwrite, dite_eq_right (Finset.disjoint_left.mp hd hj)] using
        hx j (Finset.mem_union_left _ hj)
    · exact funext fun j : ↥s =>
        (hx j.val (Finset.mem_union_right _ j.property)).trans (overwrite_val _ _ j)

variable [Fintype A] (K : I → Instrument A) (ν : ProbabilityMeasure SpinConfiguration)

theorem block_likelihood (hd : Disjoint t s) (a : I → A) (y : ↥s → A)
    (σ : SpinConfiguration) :
    likelihood K (t ∪ s) (overwrite s a y) σ =
      likelihood K t a σ * ((array fun j : ↥s => K j.val).kernel σ).mass y := by
  rw [likelihood, Finset.prod_union hd, ← Finset.prod_coe_sort s]
  apply congrArg₂ (· * ·)
  · exact Finset.prod_congr rfl fun j hj => congrArg ((K j).kernel σ).mass
      (dite_eq_right (Finset.disjoint_left.mp hd hj))
  · exact Finset.prod_congr rfl fun j _ => congrArg ((K j.val).kernel σ).mass
      (overwrite_val _ _ j)

theorem block_reads (s t : Finset I) (y : ↥s → A) :
    Reads t (fun a => (blockLaw K ν s t a).mass y) := by
  intro a b he
  have hl : likelihood K t a = likelihood K t b := by
    funext σ
    exact Finset.prod_congr rfl fun j hj => congrArg ((K j).kernel σ).mass (he j hj)
  simp only [blockLaw, conditioned, hl]

variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem block_record (hd : Disjoint t s) (a : I → A) (y : ↥s → A) :
    (table K ν).real (record t a) * (blockLaw K ν s t a).mass y =
      (table K ν).real (record t a ∩ atom s y) := by
  rw [record_atom hd, table_record, table_record]
  simp only [blockLaw, conditioned, mul_div_cancel₀ _ (likelihood_integral_pos K ν t a).ne']
  exact integral_congr_ae (Eventually.of_forall fun σ => (block_likelihood K hd a y σ).symm)

theorem block_integrable [Nonempty A] (t : Finset I) (y : ↥s → A) :
    Integrable (fun a => (blockLaw K ν s t a).mass y) (table K ν) := by
  apply Integrable.of_bound (block_reads K ν s t y).measurable.aestronglyMeasurable 1
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_pos (Law.positive _ _)]
  exact Law.le_one _ _

theorem block_integral [Nonempty A] (hd : Disjoint t s) (y : ↥s → A) {E : Set (I → A)}
    (he : ∀ a b : I → A, (∀ j ∈ t, a j = b j) → a ∈ E → b ∈ E) :
    (∫ x in E, (blockLaw K ν s t x).mass y ∂table K ν) =
      ∫ x in E, (atom s y).indicator (fun _ => (1 : ℝ)) x ∂table K ν := by
  refine integral_eq_of_records (t := t) (block_integrable K ν t y)
    ((integrable_const _).indicator (measurable_atom y)) ?_ he
  intro a
  rw [setIntegral_congr_fun (measurable_record t a)
    (g := fun _ => (blockLaw K ν s t a).mass y)
    (fun x hx => block_reads K ν s t y x a hx), setIntegral_const, smul_eq_mul,
    block_record K ν hd, setIntegral_indicator (measurable_atom y), setIntegral_const,
    smul_eq_mul, mul_one]

theorem block_eq_condExp [Nonempty A] (hd : Disjoint t s) (y : ↥s → A) :
    (fun x => (blockLaw K ν s t x).mass y) =ᵐ[table K ν]
      (table K ν)[(atom s y).indicator (fun _ => (1 : ℝ)) | cylinderEvents (t : Set I)] := by
  have hmeas : Measurable[cylinderEvents (X := fun _ : I => A) (t : Set I)]
      (fun x => (blockLaw K ν s t x).mass y) := by
    obtain ⟨g, hg⟩ := (block_reads K ν s t y).factor
    rw [hg, cylinderEvents_finset]
    exact (measurable_of_finite g).comp (measurable_iff_comap_le.mpr le_rfl)
  refine ae_eq_condExp_of_forall_setIntegral_eq cylinderEvents_le_pi
    ((integrable_const _).indicator (measurable_atom y))
    (fun _ _ _ => (block_integrable K ν t y).integrableOn) ?_ hmeas.stronglyMeasurable.aestronglyMeasurable
  intro E hE _
  rw [cylinderEvents_finset] at hE
  obtain ⟨D, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE
  apply block_integral K ν hd y
  intro x x' hx hx'
  have he : t.restrict x = t.restrict x' := funext fun j => hx j.val j.property
  exact (show t.restrict x' ∈ D from he ▸ (show t.restrict x ∈ D from hx'))

end Instrument
end UniqueCFT.Report
end

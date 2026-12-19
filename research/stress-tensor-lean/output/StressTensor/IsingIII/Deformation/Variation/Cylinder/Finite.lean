module

public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Measurable cylinders form a generating ring for the product
sigma algebra even when there are uncountably many coordinates. -/

@[expose] public section
namespace StressTensor.IsingIII.Deformation.Variation

open MeasureTheory Set
open scoped ENNReal symmDiff

variable {I : Type} {μ ν : Measure (I → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem exists_measurable_cylinder (hs : μ.MutuallySingular ν) :
    ∃ t ∈ measurableCylinders (fun _ : I => ℝ), μ.real t < 1 / 4 ∧ 3 / 4 < ν.real t := by
  let C := measurableCylinders (fun _ : I => ℝ)
  have hC : IsSetRing C :=
    ⟨empty_mem_measurableCylinders _, fun _ _ => union_mem_measurableCylinders,
      fun _ _ => sdiff_mem_measurableCylinders⟩
  have hcover : ∃ D : Set (Set (I → ℝ)), D.Countable ∧ D ⊆ C ∧ (μ + ν) (⋃₀ D)ᶜ = 0 :=
    ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr (univ_mem_measurableCylinders _),
      by simp⟩
  obtain ⟨t,ht,hgap⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing hC hcover
    generateFrom_measurableCylinders.symm hs.measurableSet_nullSet
    (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 4))
  have hmt := MeasurableSet.of_mem_measurableCylinders ht
  have he (ρ : Measure (I → ℝ)) [IsFiniteMeasure ρ] (hρ : ρ ≤ μ + ν) :
      |ρ.real t - ρ.real hs.nullSet| < 1 / 4 := by
    refine (abs_measureReal_sub_le_measureReal_symmDiff
      hmt.nullMeasurableSet hs.measurableSet_nullSet.nullMeasurableSet).trans_lt ?_
    have hp := (ENNReal.toReal_lt_toReal (measure_ne_top ρ _) ENNReal.ofReal_ne_top).mpr
      ((hρ _).trans_lt hgap)
    rwa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hp
  refine ⟨t,ht,?_,?_⟩
  · have hm := (abs_lt.mp (he μ (fun s => show μ s ≤ μ s + ν s from le_add_right le_rfl))).2
    simpa only [Measure.real, hs.measure_nullSet, ENNReal.toReal_zero, sub_zero] using hm
  have hn := (abs_lt.mp (he ν (fun s => show ν s ≤ μ s + ν s from le_add_left le_rfl))).1
  have hz : ν.real hs.nullSetᶜ = 0 := by simp [Measure.real]
  rw [probReal_compl_eq_one_sub hs.measurableSet_nullSet] at hz
  linarith

/-- A single finite projection distinguishes the product laws with a
strict gap. Reindexing by `Fin n` needs no countability of `I`. -/
theorem exists_finite_gap (hs : μ.MutuallySingular ν) :
    ∃ (n : ℕ) (a : Fin n → I) (S : Set (Fin n → ℝ)), MeasurableSet S ∧
      μ.real {x | (fun i => x (a i)) ∈ S} < 1 / 4 ∧
      3 / 4 < ν.real {x | (fun i => x (a i)) ∈ S} := by
  obtain ⟨t,ht,hμ,hν⟩ := exists_measurable_cylinder hs
  obtain ⟨s,B,hB,rfl⟩ := (mem_measurableCylinders t).mp ht
  let e := Fintype.equivFin ↥s
  let a (i : Fin (Fintype.card ↥s)) := (e.symm i).val
  let g (z : Fin (Fintype.card ↥s) → ℝ) (i : s) := z (e i)
  have hg : Measurable g := Measurable.of_eval fun i => measurable_pi_apply (e i)
  have he : {x : I → ℝ | (fun i => x (a i)) ∈ g ⁻¹' B} = cylinder s B := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mem_cylinder]
    have h : g (fun i => x (a i)) = s.restrict x := by
      funext i
      simp [g,a]
    rw [h]
  exact ⟨_,a,g ⁻¹' B,hB.preimage hg,he.symm ▸ hμ,he.symm ▸ hν⟩

end StressTensor.IsingIII.Deformation.Variation

module

public import UniqueCFT.Lattice.Report.Table

/-! Finite exterior conditioning at the actual table law. The distinguished
site can be replaced by a different instrument, so the same formula also
handles an auxiliary calibration bit or a whole target block. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical

variable {I A B : Type*}

/-- Exactly the prescribed letters on s, without any constraint elsewhere. -/
def record (s : Finset I) (a : I → A) : Set (I → A) := {x | ∀ i ∈ s, x i = a i}

theorem record_eq_cylinder (s : Finset I) (a : I → A) :
    record s a = cylinder (α := fun _ : I => A) s {s.restrict a} := by
  ext x
  exact ⟨fun h => funext fun i : ↥s => h i.val i.property,
    fun h i hi => congrFun (show s.restrict x = s.restrict a from h) ⟨i, hi⟩⟩

theorem record_insert [DecidableEq I] {s : Finset I} {i : I} (hi : i ∉ s)
    (a : I → A) (b : A) :
    record (insert i s) (Function.update a i b) = record s a ∩ {x | x i = b} := by
  ext x
  constructor
  · intro hx
    refine ⟨fun j hj => (hx j (Finset.mem_insert_of_mem hj)).trans
      (Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) _ _), ?_⟩
    exact (hx i (Finset.mem_insert_self _ _)).trans (Function.update_self _ _ _)
  · rintro ⟨hs, hb⟩ j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · rw [Function.update_self]
      exact hb
    · exact (hs j hj').trans (Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) _ _).symm

namespace Instrument

variable [Fintype A] [Fintype B] (K : I → Instrument A) (ν : ProbabilityMeasure SpinConfiguration)
  (s : Finset I) (a : I → A)

/-- Likelihood of an exterior table before normalizing the hidden spins. -/
def likelihood (σ : SpinConfiguration) : ℝ :=
  ∏ i ∈ s, ((K i).kernel σ).mass (a i)

theorem likelihood_positive (σ : SpinConfiguration) : 0 < likelihood K s a σ :=
  Finset.prod_pos fun _ _ => Law.positive _ _

theorem likelihood_local : SpinLocal (s.biUnion fun i => (K i).sites) (likelihood K s a) := by
  intro σ τ h
  exact Finset.prod_congr rfl fun i hi => (K i).locality (a i) _ _ fun x hx =>
    h x (Finset.mem_biUnion.mpr ⟨i, hi, hx⟩)

theorem likelihood_integral :
    (∫ σ, likelihood K s a σ ∂ν.toMeasure) =
      ((array fun i : ↥s => K i.val).law ν).mass (s.restrict a) := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun σ =>
    (Finset.prod_coe_sort s (fun i => ((K i).kernel σ).mass (a i))).symm

theorem likelihood_integral_pos : 0 < ∫ σ, likelihood K s a σ ∂ν.toMeasure := by
  rw [likelihood_integral]
  exact Law.positive _ _

variable (P : Instrument B)

theorem likelihood_mul_integrable (b : B) :
    Integrable (fun σ => likelihood K s a σ * (P.kernel σ).mass b) ν.toMeasure :=
  (((likelihood_local K s a).mono (Finset.subset_union_left (s₂ := P.sites))).mul
    ((P.locality b).mono Finset.subset_union_right)).integrable ν

/-- The conditional marginal for an independently sampled target instrument. -/
def conditioned : Law B where
  mass b := (∫ σ, likelihood K s a σ * (P.kernel σ).mass b ∂ν.toMeasure) /
    (∫ σ, likelihood K s a σ ∂ν.toMeasure)
  positive b := by
    apply div_pos _ (likelihood_integral_pos K ν s a)
    have hpos (σ) := mul_pos (likelihood_positive K s a σ) ((P.kernel σ).positive b)
    have hs : Function.support (fun σ => likelihood K s a σ * (P.kernel σ).mass b) = Set.univ :=
      Set.eq_univ_of_forall fun σ => (hpos σ).ne'
    rw [integral_pos_iff_support_of_nonneg (fun σ => (hpos σ).le)
      (likelihood_mul_integrable K ν s a P b), hs, measure_univ]
    exact zero_lt_one
  total := by
    rw [← Finset.sum_div, ← integral_finsetSum Finset.univ
      (fun b _ => likelihood_mul_integrable K ν s a P b)]
    simp only [← Finset.mul_sum, Law.total, mul_one]
    exact div_self (likelihood_integral_pos K ν s a).ne'

theorem conditioned_lower {m : ℝ} {b : B} (h : ∀ σ, m ≤ (P.kernel σ).mass b) :
    m ≤ (conditioned K ν s a P).mass b := by
  apply (le_div_iff₀ (likelihood_integral_pos K ν s a)).mpr
  rw [← integral_const_mul]
  refine integral_mono (((likelihood_local K s a).integrable ν).const_mul m)
    (likelihood_mul_integrable K ν s a P b) ?_
  intro σ
  exact (mul_comm _ _).le.trans
    (mul_le_mul_of_nonneg_left (h σ) (likelihood_positive K s a σ).le)

variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem table_record :
    (table K ν).real (record s a) = ∫ σ, likelihood K s a σ ∂ν.toMeasure := by
  rw [record_eq_cylinder, table_cylinder, likelihood_integral]

theorem table_record_pos : 0 < (table K ν).real (record s a) := by
  rw [table_record]
  exact likelihood_integral_pos K ν s a

/-- This is the ordinary conditional probability in the whole-table law. -/
theorem conditioned_eq_ratio [DecidableEq I] {i : I} (hi : i ∉ s) (b : A) :
    (conditioned K ν s a (K i)).mass b =
      (table K ν).real (record s a ∩ {x | x i = b}) / (table K ν).real (record s a) := by
  rw [← record_insert hi, table_record, table_record]
  unfold conditioned
  apply congrArg (· / _)
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro σ
  simp only [likelihood, Finset.prod_insert hi, Function.update_self]
  rw [mul_comm]
  apply congrArg (((K i).kernel σ).mass b * ·)
  exact Finset.prod_congr rfl fun j hj => congrArg ((K j).kernel σ).mass
    (Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) _ _).symm

end Instrument
end UniqueCFT.Report
end

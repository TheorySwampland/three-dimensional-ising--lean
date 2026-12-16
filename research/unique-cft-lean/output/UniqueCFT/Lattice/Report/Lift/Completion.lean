module

public import UniqueCFT.Lattice.Report.Lift.Support
public import UniqueCFT.Lattice.Report.Restart.Orbit
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Completion of a local even kernel sequence under geometric
one-letter error. The limiting kernel is defined everywhere,
including on exceptional fields, with pointwise parity and floor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open MeasureTheory Filter QFTModel.Ising3D Coupling
open scoped Topology Classical ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {μ : FieldLaw} {r m : ℝ} {A : Type} [Fintype A]

theorem kernel_cauchy (K : ℕ → Kernel A) (hs : ∀ j, Local (K j) r)
    (he : ∀ j b, (∫ X, |(K j X).mass b - (K (j+1) X).mass b| ∂μ.toMeasure) ≤ Restart.error j)
    (b : A) :
    ∀ᵐ X ∂μ.toMeasure, CauchySeq (fun j => (K j X).mass b) := by
  let g := fun j X => (K j X).mass b
  let f := fun j X => g j X - g (j+1) X
  have hg (j : ℕ) : Integrable (g j) μ.toMeasure :=
    (integrable_const (1 : ℝ)).mono' ((hs j).measurable b).aestronglyMeasurable
      (.of_forall fun X => by
        rw [Real.norm_eq_abs,abs_of_pos ((K j X).positive b)]
        exact (K j X).le_one b)
  have hf (j : ℕ) : Integrable (f j) μ.toMeasure := (hg j).sub (hg (j+1))
  have hsum : Summable Restart.error :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left 2
  have hl : (∑' j, eLpNorm (f j) 1 μ.toMeasure) ≠ ∞ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (tsum_le_tsum fun j => ?_) hsum.tsum_ofReal_lt_top
    rw [eLpNorm_one_eq_lintegral_eNorm (hf j).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hf j)]
    apply ENNReal.ofReal_le_ofReal
    simp only [Real.norm_eq_abs]
    exact he j b
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top le_rfl hl] with X hx
  apply cauchySeq_of_summable_dist
  simpa only [dist_eq_norm] using hx

theorem exists_kernel_limit (K : ℕ → Kernel P.menu.A) (hs : ∀ j, Local (K j) r)
    (hl : ∀ j, Floor (K j) m) (hm : 0 < m) (hf : ∀ j, Parity (K j) P.menu.flip)
    (he : ∀ j b, (∫ X, |(K j X).mass b - (K (j+1) X).mass b| ∂μ.toMeasure) ≤ Restart.error j) :
    ∃ H : Kernel P.menu.A, Local H r ∧ Floor H m ∧ Parity H P.menu.flip ∧
      ∀ᵐ X ∂μ.toMeasure, ∀ b,
        Tendsto (fun j => (K j X).mass b) atTop (𝓝 ((H X).mass b)) := by
  let v := fun X b => limsup (fun j => (K j X).mass b) atTop
  let S := {X | (∀ b, m ≤ v X b) ∧ ∑ b, v X b = 1}
  have hv (X : TemperedField) (b : P.menu.A) : v (-X) (P.menu.flip b) = v X b := by
    simp only [v,fun j => hf j X b]
  have hneg (X : TemperedField) : -X ∈ S ↔ X ∈ S := by
    have h : X ∈ S → -X ∈ S := by
      intro h
      refine ⟨fun b => ?_,?_⟩
      · obtain ⟨a,rfl⟩ := P.menu.involutive.surjective b
        exact (hv X a).symm ▸ h.1 a
      rw [← Equiv.sum_comp P.menu.involutive.toPerm (v (-X))]
      exact (Finset.sum_congr rfl fun b _ => hv X b).trans h.2
    have h' : -X ∈ S → X ∈ S := by
      intro h'
      refine ⟨fun b => ?_,?_⟩
      · exact (h'.1 (P.menu.flip b)).trans_eq (hv X b)
      have hu := Equiv.sum_comp P.menu.involutive.toPerm (v (-X))
      exact (Finset.sum_congr rfl fun b _ => (hv X b).symm).trans (hu.trans h'.2)
    exact ⟨h',h⟩
  let H : Kernel P.menu.A := fun X =>
    if h : X ∈ S then ⟨v X, fun b => hm.trans_le (h.1 b), h.2⟩ else K 0 X
  have hH (X : TemperedField) (b : P.menu.A) :
      (H X).mass b = if X ∈ S then v X b else (K 0 X).mass b := by
    by_cases h : X ∈ S <;> simp [H,h]
  refine ⟨H,?_,?_,?_,?_⟩
  · let _ : MeasurableSpace TemperedField := localField (Metric.ball 0 r)
    have hvm (b : P.menu.A) : Measurable (fun X => v X b) :=
      Measurable.limsup fun j => hs j b
    have hS' : MeasurableSet {X | ∀ b, m ≤ v X b} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun b => measurableSet_le measurable_const (hvm b)
    have hS : MeasurableSet S := hS'.inter
      (measurableSet_eq_fun (Finset.measurable_sum _ fun b _ => hvm b) measurable_const)
    intro b
    simp_rw [hH]
    exact Measurable.ite hS (hvm b) (hs 0 b)
  · intro X b
    rw [hH]
    split
    · exact ‹X ∈ S›.1 b
    exact hl 0 X b
  · intro X b
    simp only [hH,hneg,hv,hf 0 X b]
  have hseq := ae_all_iff.mpr (kernel_cauchy K hs he)
  filter_upwards [hseq] with X hx
  have ht (b : P.menu.A) : Tendsto (fun j => (K j X).mass b) atTop (𝓝 (v X b)) := by
    have hu := (hx b).tendsto_limUnder
    unfold v
    rw [hu.limsup_eq]
    exact hu
  have hgood : X ∈ S := by
    refine ⟨fun b => ge_of_tendsto (ht b) (.of_forall fun j => hl j X b),?_⟩
    have h := tendsto_finsetSum Finset.univ fun b _ => ht b
    simp only [Law.total] at h
    exact (tendsto_nhds_unique h tendsto_const_nhds)
  intro b
  rw [hH,ite_eq_left hgood]
  exact ht b

end UniqueCFT.Report.Lift
end

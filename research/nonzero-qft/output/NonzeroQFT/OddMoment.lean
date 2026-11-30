module

public import NonzeroQFT.FreeSpin
public import NonzeroQFT.FreeState
public import NonzeroQFT.OSAnalysis
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! Global spin-flip symmetry and the vanishing of odd moments. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom Filter MeasureTheory
open scoped BigOperators Topology

/-- Reverse every spin in an infinite configuration. -/
def globalSpinFlip (σ : SpinConfiguration) : SpinConfiguration := fun x => !(σ x)

private theorem measurable_globalSpinFlip : Measurable globalSpinFlip :=
  Measurable.of_eval fun x =>
    (measurable_of_countable (fun b : Bool => !b)).comp (measurable_pi_apply x)

private theorem spinValue_globalSpinFlip (σ : SpinConfiguration) (x : Site) :
    spinValue (globalSpinFlip σ) x = -spinValue σ x := by
  cases h : σ x <;> norm_num [spinValue, globalSpinFlip, h]

/-- The zero-field free-boundary thermodynamic limit is invariant under global spin flip. -/
theorem IsFreeBoundaryState.map_globalSpinFlip {β : ℝ}
    {ν : ProbabilityMeasure SpinConfiguration} (hν : IsFreeBoundaryState β ν) :
    ν.map globalSpinFlip = ν := by
  refine IsFreeBoundaryState.unique (ν := ν.map globalSpinFlip) ?_ hν
  intro sites pattern
  let C : Set SpinConfiguration := {σ | ∀ i : ↥sites, σ i.val = pattern i}
  let restrict (σ : SpinConfiguration) (i : ↥sites) := σ i.val
  have hrestrict : Measurable restrict :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  have hC : MeasurableSet C := by
    have hcyl : C = restrict ⁻¹' {pattern} := by
      ext σ
      simp [C, restrict, funext_iff]
    rw [hcyl]
    exact hrestrict (measurableSet_singleton pattern)
  have hpre : globalSpinFlip ⁻¹' C =
      {σ : SpinConfiguration | ∀ i : ↥sites, σ i.val = !(pattern i)} := by
    ext σ
    simp only [Set.mem_preimage, C, Set.mem_ofPred_eq, globalSpinFlip]
    apply forall_congr'
    intro i
    constructor <;> intro h <;> simpa only [Bool.not_not] using congrArg Bool.not h
  change Filter.Tendsto _ _ (nhds (((ν.map globalSpinFlip).toMeasure C).toReal))
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_globalSpinFlip hC, hpre]
  have hprob := hν.measureReal_cylinder_flip sites pattern
  simp only [measureReal_def] at hprob
  rw [hprob]
  exact hν sites pattern

private theorem integral_eq_zero_of_globalSpinFlip
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : CriticalState) {A : SpinConfiguration → E}
    (hA : AEStronglyMeasurable A ν.val.toMeasure)
    (hodd : ∀ σ, A (globalSpinFlip σ) = -A σ) :
    (∫ σ, A σ ∂ν.val.toMeasure) = 0 := by
  have hm : ν.val.toMeasure.map globalSpinFlip = ν.val.toMeasure :=
    congrArg ProbabilityMeasure.toMeasure ν.property.map_globalSpinFlip
  have hf : AEStronglyMeasurable A (ν.val.toMeasure.map globalSpinFlip) := by
    rw [hm]
    exact hA
  have heq := integral_map measurable_globalSpinFlip.aemeasurable hf
  simp only [hm, hodd, integral_neg] at heq
  have hz : (2 : ℝ) • (∫ σ, A σ ∂ν.val.toMeasure) = 0 := by
    rw [two_smul]
    nth_rw 1 [heq]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

private theorem measurable_spinValue (x : Site) :
    Measurable (fun σ : SpinConfiguration => spinValue σ x) :=
  (measurable_of_countable (fun b : Bool => if b then (1 : ℝ) else -1)).comp
    (measurable_pi_apply x)

/-- Any odd number of spin insertions has zero joint expectation, including repeated sites. -/
theorem spinTupleMoment_eq_zero_of_odd (ν : CriticalState) {n : ℕ} (hn : Odd n)
    (z : Fin n → Site) :
    (∫ σ, ∏ i, spinValue σ (z i) ∂ν.val.toMeasure) = 0 := by
  apply integral_eq_zero_of_globalSpinFlip ν
  · exact (Finset.measurable_prod _ fun i _ => measurable_spinValue (z i)).aestronglyMeasurable
  · intro σ
    simp only [spinValue_globalSpinFlip, Finset.prod_neg, Finset.card_univ,
      Fintype.card_fin, hn.neg_one_pow, neg_one_mul]

/-- Every odd-order joint cutoff moment vanishes on all joint tests. -/
theorem cutoffJointMoment_eq_zero_of_odd (ν : CriticalState) (p : NormalizationProbe)
    (a : ℝ) {n : ℕ} (hn : Odd n) (f : Test 2 n) :
    cutoffJointMoment ν p a n f = 0 := by
  unfold cutoffJointMoment
  apply integral_eq_zero_of_globalSpinFlip ν
  · apply Measurable.aestronglyMeasurable
    apply Measurable.tsum
    intro z
    apply Measurable.mul_const
    apply Complex.continuous_ofReal.measurable.comp
    apply Finset.measurable_prod
    intro i _
    exact ((measurable_spinValue (z i)).const_mul (a ^ 3)).const_mul _
  · intro σ
    rw [← tsum_neg]
    apply tsum_congr
    intro z
    simp only [spinValue_globalSpinFlip, mul_neg, Finset.prod_neg, Finset.card_univ,
      Fintype.card_fin, hn.neg_one_pow, one_mul, Complex.ofReal_neg, neg_mul]

/-- Odd arities remain zero in every joint distribution limit. -/
theorem CutoffJointConvergenceAlong.eq_zero_of_odd {ν : CriticalState}
    {p : NormalizationProbe} {a : ℕ → ℝ} {M : MomentDistribution}
    {l : Filter ℕ} [l.NeBot] (hc : CutoffJointConvergenceAlong ν.val p a M l)
    {n : ℕ} (hn : Odd n) (f : Test 2 n) : M n f = 0 := by
  apply tendsto_nhds_unique (hc n f)
  exact (tendsto_const_nhds (x := (0 : ℂ))).congr
    fun j => (cutoffJointMoment_eq_zero_of_odd ν p (a j) hn f).symm

end ConstructiveQFT.Model.Ising3D.ScalingLimit

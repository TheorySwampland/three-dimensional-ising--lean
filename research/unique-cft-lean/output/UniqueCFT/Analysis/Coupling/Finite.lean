module

public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.Probability.Kernel.Representation

/-!
# Exact coupling of finite observable labels

Suppose the second marginal assigns at least a fraction c of the first
marginal's mass to every common label. Reserve that fraction of the
conditional laws, then use one common residual measure for the remaining
mass. This constructs exact marginals with mismatch probability at most
one minus c, even when the alphabets have null labels.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open MeasureTheory Set
open scoped ENNReal

variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I]

/-- Preimage of a single label. -/
def part (q : X → I) (i : I) := q ⁻¹' {i}

omit [Fintype I] in
theorem measurableSet_part {q : X → I} (hq : Measurable q) (i : I) :
    MeasurableSet (part q i) := hq (measurableSet_singleton _)

variable {q : X → I} {r : Y → I} (μ : Measure X) (ν : Measure Y)

theorem mass_sum (hq : Measurable q) :
    ∑ i, μ (part q i) = μ univ := by
  have hd : Pairwise (Function.onFun Disjoint (part q)) := by
    intro i j h
    exact disjoint_left.mpr fun x hx hy => h ((show q x = i from hx).symm.trans hy)
  have hu := measure_iUnion (μ := μ) hd (measurableSet_part hq)
  rw [tsum_fintype] at hu
  rw [← hu]
  congr 1
  exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨q x, rfl⟩

theorem mass_inter_sum (hq : Measurable q) (A : Set X) :
    ∑ i, μ (A ∩ part q i) = μ A := by
  simpa only [Measure.restrict_apply (measurableSet_part hq _), Measure.restrict_apply_univ,
    inter_comm A] using mass_sum (μ.restrict A) hq

theorem lintegral_label (hq : Measurable q) (g : I → ℝ≥0∞) :
    (∫⁻ x, g (q x) ∂μ) = ∑ i, μ (part q i) * g i := by
  classical
  let F i := (part q i).indicator (fun _ => g i)
  have h x : g (q x) = ∑ i, F i x := by
    simp [F, indicator, part]
  simp_rw [h]
  rw [lintegral_finsetSum _ (fun i _ => measurable_const.indicator (measurableSet_part hq i))]
  exact Finset.sum_congr rfl fun i _ =>
    (lintegral_indicator_const (measurableSet_part hq i) _).trans (mul_comm _ _)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The fallback at a null label is immaterial to any weighted sum. -/
def conditional (B : Set Y) : Measure Y :=
  if ν B = 0 then ν else (ν B)⁻¹ • ν.restrict B

instance conditional_probability (B : Set Y) : IsProbabilityMeasure (conditional ν B) := by
  unfold conditional
  split
  · infer_instance
  · rename_i h
    exact ⟨by rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel h (measure_ne_top ν B)]⟩

theorem mass_conditional (B : Set Y) : ν B • conditional ν B = ν.restrict B := by
  rw [conditional]
  split
  · rename_i h
    rw [h, zero_smul, Measure.restrict_eq_zero.mpr h]
  · rename_i h
    rw [smul_smul, ENNReal.mul_inv_cancel h (measure_ne_top ν B), one_smul]

/-- Mixture using the first label probabilities and the second conditional laws. -/
def mixture (q : X → I) (r : Y → I) :=
  ∑ i, μ (part q i) • conditional ν (part r i)

omit [MeasurableSpace I] [MeasurableSingletonClass I] [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] in
theorem mixture_apply (A : Set Y) :
    mixture μ ν q r A = ∑ i, μ (part q i) * conditional ν (part r i) A := by
  simp only [mixture, sum_apply, smul_apply, smul_eq_mul]

theorem mixture_probability (hq : Measurable q) : IsProbabilityMeasure (mixture μ ν q r) :=
  ⟨by simp only [mixture_apply, measure_univ, mul_one, mass_sum μ hq]⟩

omit [IsProbabilityMeasure μ] in
theorem mixture_le (hr : Measurable r) {c : ℝ≥0∞}
    (h : ∀ i, c * μ (part q i) ≤ ν (part r i)) :
    c • mixture μ ν q r ≤ ν := by
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [smul_apply, smul_eq_mul, mixture_apply, Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) (mass_inter_sum ν hr A).le
  rw [← mul_assoc]
  have he := congrArg (fun m : Measure Y => m A) (mass_conditional ν (part r i))
  simp only [smul_apply, smul_eq_mul, Measure.restrict_apply hA] at he
  exact (mul_le_mul_left (h i) _).trans_eq he

/-- A probability kernel indexed by the labels of the first marginal.
It reproduces the second marginal exactly. -/
theorem exists_label_measures (hq : Measurable q) (hr : Measurable r)
    {c : ℝ≥0∞} (hc : 0 < c) (hc' : c ≤ 1)
    (h : ∀ i, c * μ (part q i) ≤ ν (part r i)) :
    ∃ B : I → Measure Y, (∀ i, IsProbabilityMeasure (B i)) ∧
      (∀ A : Set Y, ∑ i, μ (part q i) * B i A = ν A) ∧
      ∀ i, μ (part q i) ≠ 0 → B i (part r i)ᶜ ≤ 1 - c := by
  let D := c • mixture μ ν q r
  have hd : D ≤ ν := mixture_le μ ν hr h
  have : IsFiniteMeasure D := ⟨(hd univ).trans_lt (measure_lt_top ν _)⟩
  have : IsProbabilityMeasure (mixture μ ν q r) := mixture_probability μ ν hq
  have hR : (ν - D) univ = 1 - c := by
    rw [Measure.sub_apply MeasurableSet.univ hd]
    simp only [D, smul_apply, smul_eq_mul, measure_univ, mul_one]
  refine ⟨fun i => ν - D + c • conditional ν (part r i), ?_, ?_, ?_⟩
  · intro i
    exact ⟨by rw [add_apply, hR, smul_apply, smul_eq_mul, measure_univ, mul_one,
      tsub_add_cancel_of_le hc']⟩
  · intro A
    conv_rhs => rw [← Measure.sub_add_cancel_of_le hd]
    rw [add_apply]
    simp only [add_apply, smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      ← Finset.sum_mul, mass_sum μ hq, measure_univ, one_mul]
    congr 1
    rw [show D = c • mixture μ ν q r from rfl, smul_apply, smul_eq_mul,
      mixture_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · intro i hi
    have hi' : ν (part r i) ≠ 0 :=
      ((pos_iff_ne_zero.mpr (mul_ne_zero hc.ne' hi)).trans_le (h i)).ne'
    rw [add_apply, smul_apply, smul_eq_mul, conditional, ite_eq_right hi', smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_part hr i).compl, compl_inter_self, measure_empty,
      mul_zero, mul_zero, add_zero, ← hR]
    exact measure_mono (subset_univ _)

end UniqueCFT.Coupling

end

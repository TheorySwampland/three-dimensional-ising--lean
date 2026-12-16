module

public import UniqueCFT.Observation.ConcentrationSquare
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp

/-!
Weighted square exponential estimates. The weights need not be normalized and
the family can be empty. The coordinate estimates need only hold under the
common law. The coordinates may be dependent.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory Real Filter

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {K c : ℝ} {m : ι → Ω → ℝ} {w : ι → ℝ} {h : Ω → ℝ}

private theorem weighted_exp_le (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < ∑ i, w i) (c : ℝ) (x : ι → ℝ) :
    exp (c * ∑ i, w i * x i) ≤
      ∑ i, (w i / ∑ j, w j) * exp ((c * ∑ j, w j) * x i) := by
  let W := ∑ j, w j
  have hw' : ∀ i ∈ Finset.univ, 0 ≤ w i / W := fun i _ => div_nonneg (hw i) hW.le
  have hW' : ∑ i, w i / W = 1 := by rw [← Finset.sum_div, div_self hW.ne']
  have he : c * ∑ i, w i * x i = ∑ i, w i / W * (c * W * x i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hn : W ≠ 0 := hW.ne'
    field_simp
  rw [he]
  exact convexOn_exp.map_sum_le hw' hW' (fun _ _ => Set.mem_univ _)

/-- A weighted square bound by convexity, including the zero total weight case. -/
theorem weighted_square_exp (hw : ∀ i, 0 ≤ w i) (hK : 1 ≤ K)
    (hm : ∀ i, SquareExpBound μ (m i) (c * ∑ j, w j) K)
    (hh : AEStronglyMeasurable h μ) (hn : ∀ᵐ z ∂μ, 0 ≤ h z)
    (hle : ∀ᵐ z ∂μ, h z ≤ exp (c * ∑ i, w i * m i z ^ 2)) :
    Integrable h μ ∧ (∫ z, h z ∂μ) ≤ K := by
  let W := ∑ i, w i
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ => hw i
  rcases hW.eq_or_lt with he | hp
  · have hz (i : ι) : w i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hw j)).mp he.symm i (Finset.mem_univ i)
    have h1 : ∀ᵐ z ∂μ, h z ≤ 1 := by simpa only [hz, zero_mul, Finset.sum_const_zero,
      mul_zero, exp_zero] using hle
    have hi := (integrable_const 1).mono_nonneg hh hn h1
    exact ⟨hi, (integral_mono_ae hi (integrable_const _) h1).trans (by simpa using hK)⟩
  let H (i : ι) (z : Ω) := w i / W * exp (c * W * m i z ^ 2)
  have hI (i : ι) (_ : i ∈ Finset.univ) : Integrable (H i) μ :=
    (hm i).integrable.const_mul _
  have hsum : ∀ᵐ z ∂μ, h z ≤ ∑ i, H i z :=
    hle.mono fun z hz => hz.trans (weighted_exp_le w hw hp c (fun i => m i z ^ 2))
  have hs := integrable_finsetSum Finset.univ hI
  have hi := hs.mono_nonneg hh hn hsum
  refine ⟨hi, (integral_mono_ae hi hs hsum).trans ?_⟩
  rw [integral_finsetSum _ hI]
  calc
    _ ≤ ∑ i, (w i / W) * K := by
      refine Finset.sum_le_sum fun i _ => ?_
      unfold H
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hm i).integral_le (div_nonneg (hw i) hp.le)
    _ = K := by rw [← Finset.sum_mul, ← Finset.sum_div, div_self hp.ne', one_mul]

end UniqueCFT.Observation
end

module

public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith

/-! Real moment and covariance estimates for bounded observation tests.
No independence between cell observables is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U V F : Ω → ℝ} {A B D : ℝ}

/-- First absolute moment controlled by a bound on the second moment. -/
theorem integral_abs_le_of_sq (hU : MemLp U 2 μ) (hA : 0 ≤ A)
    (h : (∫ x, U x ^ 2 ∂μ) ≤ A ^ 2) : (∫ x, |U x| ∂μ) ≤ A := by
  have hv := variance_nonneg |U| μ
  rw [variance_eq_sub hU.abs] at hv
  simp only [Pi.pow_apply, Pi.abs_apply, sq_abs] at hv
  exact le_of_sq_le_sq ((sub_nonneg.mp hv).trans h) hA

/-- A covariance bound with no spatial separation, used on the innermost
part of a test. The arguments A and B are strict upper scales. -/
theorem abs_covariance_le_of_sq (hU : MemLp U 2 μ) (hV : MemLp V 2 μ)
    (hA : 0 < A) (hB : 0 < B)
    (hu : (∫ x, U x ^ 2 ∂μ) ≤ A ^ 2) (hv : (∫ x, V x ^ 2 ∂μ) ≤ B ^ 2) :
    |covariance U V μ| ≤ A * B := by
  have h1 : variance U μ ≤ A ^ 2 := by
    rw [variance_eq_sub hU]
    exact (sub_le_self _ (sq_nonneg _)).trans hu
  have h2 : variance V μ ≤ B ^ 2 := by
    rw [variance_eq_sub hV]
    exact (sub_le_self _ (sq_nonneg _)).trans hv
  have hp := variance_nonneg (B • U + A • V) μ
  have hm := variance_nonneg (B • U - A • V) μ
  rw [variance_add (hU.const_smul B) (hV.const_smul A)] at hp
  rw [variance_sub (hU.const_smul B) (hV.const_smul A)] at hm
  rw [variance_smul, variance_smul, covariance_smul_left, covariance_smul_right] at hp hm
  have h1' := mul_le_mul_of_nonneg_left h1 (sq_nonneg B)
  have h2' := mul_le_mul_of_nonneg_left h2 (sq_nonneg A)
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ (mul_pos hA hB) <;>
    linarith only [hp, hm, h1', h2']

/-- Multiplicative mixing on separated supports. The constant D may already
include a reflection gain or a second box factor. -/
def MixingBound (μ : Measure Ω) (U V : Ω → ℝ) (D : ℝ) : Prop :=
  |covariance U V μ| ≤ D * (∫ x, |U x| ∂μ) * (∫ x, |V x| ∂μ)

theorem MixingBound.of_sq (h : MixingBound μ U V D) (hD : 0 ≤ D)
    (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : (∫ x, U x ^ 2 ∂μ) ≤ A ^ 2) (hv : (∫ x, V x ^ 2 ∂μ) ≤ B ^ 2) :
    |covariance U V μ| ≤ D * A * B :=
  h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (integral_abs_le_of_sq hU hA hu) hD)
    (integral_abs_le_of_sq hV hB hv)
    (integral_nonneg fun _ => abs_nonneg _) (mul_nonneg hD hA))

theorem integral_abs_le_one (hF : MemLp F 2 μ) (hf : ∀ᵐ x ∂μ, |F x| ≤ 1) :
    (∫ x, |F x| ∂μ) ≤ 1 := by
  have hi := hF.integrable (by norm_num)
  simpa using integral_mono_ae hi.abs (integrable_const (1 : ℝ)) hf

/-- For a bounded test the centering costs at most a factor two. -/
theorem abs_covariance_le_two (hU : MemLp U 2 μ) (hF : MemLp F 2 μ)
    (hf : ∀ᵐ x ∂μ, |F x| ≤ 1) :
    |covariance U F μ| ≤ 2 * ∫ x, |U x| ∂μ := by
  have hi := hU.integrable (by norm_num)
  have hprod : |∫ x, (U * F) x ∂μ| ≤ ∫ x, |U x| ∂μ := by
    apply abs_integral_le_integral_abs.trans
    apply integral_mono_ae (hU.integrable_mul hF).abs hi.abs
    filter_upwards [hf] with x hx
    rw [Pi.mul_apply, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hx
  rw [covariance_eq_sub hU hF, two_mul]
  apply (abs_sub _ _).trans
  apply add_le_add hprod
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    (abs_integral_le_integral_abs.trans (integral_abs_le_one hF hf))).trans
      abs_integral_le_integral_abs

/-- Cosine turns a scalar observable into a uniformly bounded test. -/
theorem memLp_cos (hU : MemLp U 2 μ) : MemLp (fun x => Real.cos (U x)) 2 μ :=
  MemLp.of_bound (Real.continuous_cos.comp_aestronglyMeasurable hU.aestronglyMeasurable) 1
    (Filter.Eventually.of_forall fun x => by simpa using Real.abs_cos_le_one (U x))

/-- The second moment of a cosine increment is bounded by that of its
linear increment, also when the two inputs overlap. -/
theorem integral_sq_cos_sub_le (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) :
    (∫ x, (Real.cos (U x) - Real.cos (V x)) ^ 2 ∂μ) ≤ ∫ x, (U x - V x) ^ 2 ∂μ := by
  apply integral_mono ((memLp_cos hU).sub (memLp_cos hV)).integrable_sq
    (hU.sub hV).integrable_sq
  intro x
  exact sq_le_sq.mpr (Real.abs_cos_sub_cos_le _ _)

end UniqueCFT.Observation
end

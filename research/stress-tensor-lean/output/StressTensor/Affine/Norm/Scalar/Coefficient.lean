module

public import StressTensor.Affine.Norm.Scalar.Tensor
import StressTensor.Affine.Chaos.Main
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The conditional fourth moment of the amplified likelihood controls
every scalar derivative coefficient with the same exterior input law. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Norm.Scalar

open MeasureTheory UniqueCFT.Observation UniqueCFT.Observation.Mixture
open ProbabilityTheory (stdGaussian variance_nonneg variance_eq_sub)
open Translation (IntegralBound)

variable {Ω I X : Type*} [Fintype Ω] [Fintype I] [MeasurableSpace X]
    {ρ : Measure X} [IsProbabilityMeasure ρ] {p : X → Ω → ℝ}
    {S V : Ω → EuclideanSpace ℝ I} {γ : I → ℝ} {H K : ℝ}

private theorem square_le (q : Ω → ℝ) (T : Ω → EuclideanSpace ℝ I) :
    (∫ y, density q T y ^ 2 ∂stdGaussian (EuclideanSpace ℝ I)) ^ 2 ≤
      ∫ y, density q T y ^ 4 ∂stdGaussian (EuclideanSpace ℝ I) := by
  have hi : MemLp (fun y => density q T y ^ 2) 2 (stdGaussian (EuclideanSpace ℝ I)) := by
    apply (memLp_two_iff_integrable_sq
      (((continuous_density q T).pow 2).aestronglyMeasurable)).mpr
    simp only [Pi.pow_apply, ← pow_mul, show 2 * 2 = 4 from rfl]
    exact (Chaos.density_fourth q T).1
  have hv := variance_nonneg (fun y => density q T y ^ 2) (stdGaussian (EuclideanSpace ℝ I))
  rw [variance_eq_sub hi] at hv
  simpa only [Pi.pow_apply, ← pow_mul, show 2 * 2 = 4 from rfl] using sub_nonneg.mp hv

theorem coefficient_of_fourth (mp : ∀ i, Measurable fun x => p x i)
    (hV : ∀ i k, V i k = γ k * S i k) (hγ : ∀ i, |γ i| ≤ H) (hH : 0 ≤ H)
    (hK : 0 ≤ K)
    (h : RpowBound (ρ.prod (stdGaussian (EuclideanSpace ℝ I)))
      (conditionalDensity p (fun i => (8:ℝ) • S i)) 4 K) :
    CoefficientBound ρ p S V (H^2 * Real.sqrt K) := by
  let T := fun i => (8:ℝ) • S i
  have hq := IntegralBound.fourth h
  have hh : IntegralBound ρ (fun x =>
      ∫ y, density (p x) T y ^ 4 ∂stdGaussian (EuclideanSpace ℝ I)) K :=
    ⟨hq.integrable.integral_prod_left, (integral_prod _ hq.integrable).symm.trans_le hq.le⟩
  intro n
  let c := H^2 * n.factorial * (1/16 : ℝ)^n
  have hc : c^2 * K = (H^2 * Real.sqrt K * n.factorial * (1/16 : ℝ)^n)^2 := by
    simp only [c, mul_pow, Real.sq_sqrt hK]
    ring
  rw [← hc]
  refine (hh.scale (sq_nonneg c)).mono ?_ (fun _ => sq_nonneg _) (fun x => ?_)
  · refine (Finset.measurable_fun_sum _ fun _ _ => Measurable.pow_const ?_ 2).pow_const _
    exact Finset.measurable_fun_sum _ fun i _ => (mp i).mul_const _
  · refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (sum_le (p x) S V γ hV hγ hH n) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (square_le (p x) T) (sq_nonneg c)

end StressTensor.Affine.Norm.Scalar
end

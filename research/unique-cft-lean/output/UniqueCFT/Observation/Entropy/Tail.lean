module

public import UniqueCFT.Observation.Entropy.Series
public import UniqueCFT.Observation.Entropy.Moment
public import UniqueCFT.Observation.MixtureScaling
import Mathlib.Tactic.Linarith

/-! A uniform geometric tail from a larger signal. Positivity of the
squared tensor coefficients turns a second moment at amplitude t > 1
into a geometric estimate at amplitude one. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory ProbabilityTheory

/-- A nonnegative exponential series bounded at a larger argument
controls every unscaled tensor coefficient. -/
theorem factorial_term_le_of_scaled {a : ℕ → ℝ} {s K t : ℝ} (ht : 0 < t)
    (ha : ∀ n, 0 ≤ a n)
    (hs : HasSum (fun n => (t ^ 2) ^ n * a n / n.factorial) s) (hk : s ≤ K) (n : ℕ) :
    a n ≤ K * (t ^ 2)⁻¹ ^ n * n.factorial := by
  have ha' (j : ℕ) : 0 ≤ (t ^ 2) ^ j * a j / j.factorial :=
    div_nonneg (mul_nonneg (pow_nonneg (sq_nonneg _) _) (ha j)) (Nat.cast_nonneg _)
  have h₁ : (t ^ 2) ^ n * a n / n.factorial ≤ K := by
    simpa only [Finset.sum_singleton] using
      (sum_le_hasSum {n} (fun j _ => ha' j) hs).trans hk
  rw [inv_pow, mul_comm K, mul_assoc, le_inv_mul_iff₀ (by positivity : 0 < (t ^ 2) ^ n)]
  exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))).mp h₁

/-- Positive densities have a nonnegative cross term, so only twice
the common second moment is needed. -/
theorem integral_sub_sq_le_of_rpowBound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u v : Ω → ℝ} {K : ℝ} (hu : IsDensity μ u) (hv : IsDensity μ v)
    (hU : RpowBound μ u 2 K) (hV : RpowBound μ v 2 K)
    (hi : Integrable (fun x => (u x - v x) ^ 2) μ) :
    (∫ x, (u x - v x) ^ 2 ∂μ) ≤ 2 * K := by
  have hj := hU.integrable.add hV.integrable
  refine (integral_mono_ae hi hj ?_).trans ?_
  · filter_upwards [hu.positive, hv.positive] with x hx hy
    simp only [Pi.add_apply, Real.rpow_two]
    nlinarith [mul_nonneg hx.le hy.le]
  · simp only [Pi.add_apply]
    rw [integral_add hU.integrable hV.integrable, two_mul]
    exact add_le_add hU.integral_le hV.integral_le

namespace Mixture

variable {X : Type*} [MeasurableSpace X] {Ω Ω' ι : Type*}
  [Fintype Ω] [Fintype Ω'] [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (ρ : Measure X) [IsProbabilityMeasure ρ]

/-- The tail is uniform in dimension, the number of spins and the law
of the exterior record. The two posteriors can be different. -/
theorem conditionalMomentDistanceSq_le_of_scaled
    (p : X → Ω → ℝ) (q : X → Ω' → ℝ) (S : Ω → E) (T : Ω' → E)
    (b : OrthonormalBasis ι ℝ E)
    (mp : ∀ i, Measurable fun x => p x i) (hp : ∀ x i, 0 ≤ p x i)
    (hp1 : ∀ x, ∑ i, p x i = 1)
    (mq : ∀ j, Measurable fun x => q x j) (hq : ∀ x j, 0 ≤ q x j)
    (hq1 : ∀ x, ∑ j, q x j = 1)
    {K t : ℝ} (ht : 1 < t)
    (hU : RpowBound (ρ.prod (stdGaussian E)) (conditionalDensity p (fun i => t • S i)) 2 K)
    (hV : RpowBound (ρ.prod (stdGaussian E)) (conditionalDensity q (fun j => t • T j)) 2 K)
    (n : ℕ) :
    conditionalMomentDistanceSq ρ p q S T b n ≤ 2 * K * (t ^ 2)⁻¹ ^ n * n.factorial := by
  have hu := isDensity_conditionalDensity ρ p (fun i => t • S i) mp hp hp1
  have hv := isDensity_conditionalDensity ρ q (fun j => t • T j) mq hq hq1
  have hi := integrable_conditionalDensity_sub_sq ρ p q (fun i => t • S i)
    (fun j => t • T j) mp hp hp1 mq hq hq1
  have hs := hasSum_conditionalMomentDistanceSq ρ p q (fun i => t • S i)
    (fun j => t • T j) b mp hp hp1 mq hq hq1
  simp only [conditionalMomentDistanceSq_smul] at hs
  exact factorial_term_le_of_scaled (zero_lt_one.trans ht)
    (conditionalMomentDistanceSq_nonneg ρ p q S T b) hs
    (integral_sub_sq_le_of_rpowBound hu hv hU hV hi) n

end Mixture
end UniqueCFT.Observation
end

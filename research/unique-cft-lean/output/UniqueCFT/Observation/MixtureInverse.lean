module

public import UniqueCFT.Observation.MixtureAmplification
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positive and inverse moments directly from one amplified second moment.
The constant is unchanged. The proof has no dependence on the ambient
dimension or the support of the prior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Mixture

open MeasureTheory ProbabilityTheory Gaussian Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [Fintype Ω]
  (p : Ω → ℝ) (S : Ω → E) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)

theorem integral_weightedPair_amplification {a : ℝ} (ha : 0 < a) :
    (∫ y, weightedPair p p S S (fun i j => exp (π ^ 2 / 8 * a * (a + 2) * ⟪S i, S j⟫)) y
      ∂stdGaussian E) = ∫ y, density p (fun i => amplification a • S i) y ^ 2 ∂stdGaussian E := by
  rw [integral_weightedPair]
  simp only [sq (density _ _ _), integral_density_mul_smul, ← sq (amplification a),
    amplification_sq ha]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc (p i * p j), ← exp_add, add_mul 1, one_mul, add_comm]

include hp h1

theorem integrable_energy_log_density (a : ℝ) :
    Integrable (energy a (log ∘ density p S)) (stdGaussian E) := by
  have hc := continuous_energy a (contDiff_log_density p S hp h1)
  refine Integrable.of_bound hc.aestronglyMeasurable
    (exp (π ^ 2 / 8 * a ^ 2 * (∑ i, ‖S i‖) ^ 2)) ?_
  refine Filter.Eventually.of_forall fun y => ?_
  rw [Real.norm_of_nonneg (energy_pos _ _ _).le]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_log_density_le p S hp h1 y) _) (by positivity))

/-- Integrating the pointwise interpolation absorbs its inverse-power
term by the independent-copy Gaussian rotation inequality. -/
theorem integral_energy_le_amplified {a : ℝ} (ha : 1 ≤ a) :
    (∫ y, energy a (log ∘ density p S) y ∂stdGaussian E) ≤
      ∫ y, density p (fun i => amplification a • S i) y ^ 2 ∂stdGaussian E := by
  have ha₀ := zero_lt_one.trans_le ha
  have hi := integrable_energy_log_density p S hp h1 a
  have hneg := (moments_energy (isDensity p S hp h1) (contDiff_log_density p S hp h1) ha hi).2
  have hw := integrable_weightedPair p p S S
    (fun i j => exp (π ^ 2 / 8 * a * (a + 2) * ⟪S i, S j⟫))
  have h := integral_mono (hi.const_mul (a + 2))
    ((hw.const_mul a).fun_add (hneg.integrable.const_mul 2))
    (energy_le_weightedPair p S hp h1 ha₀)
  rw [integral_const_mul, integral_add (hw.const_mul a) (hneg.integrable.const_mul 2),
    integral_const_mul, integral_const_mul, integral_weightedPair_amplification p S ha₀] at h
  apply (mul_le_mul_iff_right₀ ha₀).mp
  linarith only [h, hneg.integral_le]

/-- One positive second moment at the stated amplitude suffices for
both signs of any real moment of order at least one. -/
theorem rpowBound_of_amplified {a K : ℝ} (ha : 1 ≤ a)
    (hK : RpowBound (stdGaussian E) (density p (fun i => amplification a • S i)) 2 K) :
    RpowBound (stdGaussian E) (density p S) a K ∧
    RpowBound (stdGaussian E) (density p S) (-a) K := by
  have h := (integral_energy_le_amplified p S hp h1 ha).trans
    (show (∫ y, density p (fun i => amplification a • S i) y ^ 2 ∂stdGaussian E) ≤ K by
      simpa only [Real.rpow_two] using hK.integral_le)
  obtain ⟨h₁, h₂⟩ := moments_energy (isDensity p S hp h1)
    (contDiff_log_density p S hp h1) ha (integrable_energy_log_density p S hp h1 a)
  exact ⟨h₁.mono h, h₂.mono h⟩

theorem rpowBound_inv_of_amplified {K : ℝ}
    (hK : RpowBound (stdGaussian E) (density p (fun i => amplification 1 • S i)) 2 K) :
    RpowBound (stdGaussian E) (density p S) (-1) K :=
  (rpowBound_of_amplified p S hp h1 le_rfl hK).2

end UniqueCFT.Observation.Mixture
end

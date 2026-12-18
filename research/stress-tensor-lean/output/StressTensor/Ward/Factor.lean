module

public import StressTensor.Ward.Noise
public import StressTensor.Ward.Polynomial

/-! A common even-moment estimate for each marked leg of the
Wick product under the true finite Gaussian mixture. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem factor_integrable (q s : E) (n : ℕ) :
    Integrable (fun y => factor q (y + s) ^ n) (stdGaussian E) := by
  have h : MemLp (fun y => factor q (y + s)) n (stdGaussian E) :=
    (linear_shift_lp q s n (by simp)).abs.add (memLp_const _)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (factor_nonneg _ _)] using h.integrable_norm_pow'

theorem factor_shift (q s : E) (n : ℕ) (hn : 0 < n) :
    (∫ y, factor q (y + s) ^ n ∂stdGaussian E) ≤
      3 ^ n * ((gaussianCost n + 1) * ‖q‖ ^ n + |⟪q, s⟫| ^ n) := by
  have h (y : E) : factor q (y+s) ^ n ≤ 3 ^ n *
      ((|⟪q, y⟫| ^ n + |⟪q, s⟫| ^ n) + ‖q‖ ^ n) := by
    refine (pow_le_pow_left₀ (factor_nonneg _ _) ?_ n).trans
      (three_power (abs_nonneg _) (abs_nonneg _) (norm_nonneg _) _)
    rw [factor, inner_add_right]
    exact add_le_add_left (abs_add_le _ _) _
  have hi := integrable_noise q n
  apply (integral_mono (factor_integrable q s n) _ h).trans_eq
  · rw [integral_const_mul, integral_add (hi.fun_add (integrable_const _)) (integrable_const _),
      integral_add hi (integrable_const _), noise_moment q n hn]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  · exact ((hi.add (integrable_const _)).add (integrable_const _)).const_mul _

def factorScale (n : ℕ) : ℝ := 3 ^ n * (gaussianCost n + 2)

theorem factorScale_nonneg (n : ℕ) : 0 ≤ factorScale n :=
  mul_nonneg (by positivity) (add_nonneg (gaussianCost_nonneg _) (by positivity))

variable [Fintype Ω] (p : Ω → ℝ) (S : Ω → E) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
include hp h1

theorem factor_report_integrable (q : E) (n : ℕ) :
    Integrable (fun y => factor q y ^ n) (Local.reportLaw p S) := by
  have hm : Measurable (fun y => factor q y ^ n) := by unfold factor; fun_prop
  rw [Local.reportLaw, (UniqueCFT.Observation.Mixture.isDensity p S hp h1).integrable_densityMeasure_iff]
  simp only [UniqueCFT.Observation.Mixture.density, Finset.sum_mul, mul_assoc]
  exact integrable_finsetSum _ fun i _ =>
    (Local.integrable_shifted (S i) _ hm (factor_integrable q _ n)).const_mul _

/-- The scale u controls both the signal moment and the instrument.
The estimate has no dependence on the number of measured coordinates. -/
theorem factor_report (q : E) {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : ‖q‖ ≤ u)
    (hs : (∑ i, p i * |⟪q, S i⟫| ^ n) ≤ u ^ n) :
    (∫ y, factor q y ^ n ∂Local.reportLaw p S) ≤ factorScale n * u ^ n := by
  rw [Local.integral_report p S hp h1 _ (by unfold factor; fun_prop)
    (fun i => factor_integrable q (S i) n)]
  refine (Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (factor_shift q (S i) n hn) (hp i))).trans ?_
  have he (i : Ω) : p i * (3 ^ n * ((gaussianCost n + 1) * ‖q‖ ^ n + |⟪q, S i⟫| ^ n)) =
      3 ^ n * (p i * ((gaussianCost n + 1) * ‖q‖ ^ n) + p i * |⟪q, S i⟫| ^ n) := by ring
  simp only [he, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul]
  have hle := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg q) hu n)
    (add_nonneg (gaussianCost_nonneg n) zero_le_one)
  refine (mul_le_mul_of_nonneg_left (add_le_add hle hs) (by positivity : 0 ≤ (3 : ℝ) ^ n)).trans_eq ?_
  unfold factorScale
  ring

end StressTensor.Ward
end

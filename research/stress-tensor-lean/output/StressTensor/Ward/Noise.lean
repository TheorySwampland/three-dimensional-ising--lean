module

public import StressTensor.Ward.Wick

/-! Dimension-independent even moments of the instrumental part. The
bound is homogeneous in the probe and includes a zero probe. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open Filter MeasureTheory ProbabilityTheory UniqueCFT.Observation.Gaussian
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def gaussianCost (n : ℕ) : ℝ := ∫ t : ℝ, |t| ^ n ∂gaussianReal 0 1

theorem gaussianCost_nonneg (n : ℕ) : 0 ≤ gaussianCost n :=
  integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _

theorem integrable_noise (q : E) (n : ℕ) :
    Integrable (fun y => |⟪q, y⟫| ^ n) (stdGaussian E) := by
  have h : MemLp (fun y => ⟪q, y⟫) n (stdGaussian E) :=
    IsGaussian.memLp_dual _ (innerSL ℝ q) _ (by simp)
  simpa only [Real.norm_eq_abs] using h.integrable_norm_pow'

theorem noise_moment (q : E) (n : ℕ) (hn : 0 < n) :
    (∫ y, |⟪q, y⟫| ^ n ∂stdGaussian E) = ‖q‖ ^ n * gaussianCost n := by
  by_cases h : q = 0
  · subst q
    simp [zero_pow hn.ne']
  let u := ‖q‖⁻¹ • q
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos
      (inv_pos.mpr (norm_pos_iff.mpr h)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have hl : HasLaw (fun y => ⟪u, y⟫) (gaussianReal 0 1) (stdGaussian E) := by
    simpa only [hu, one_pow, Real.toNNReal_one] using hasLaw_inner u
  have he (y : E) : |⟪q, y⟫| ^ n = ‖q‖ ^ n * |⟪u, y⟫| ^ n := by
    rw [← mul_pow, ← abs_of_nonneg (norm_nonneg q), ← abs_mul,
      ← real_inner_smul_left, show ‖q‖ • u = q from smul_inv_smul₀ (norm_ne_zero_iff.mpr h) q]
  simp_rw [he]
  rw [integral_const_mul]
  exact congrArg (‖q‖ ^ n * ·) (hl.integral_comp (f := fun t => |t| ^ n) (by fun_prop))

theorem three_power {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (n : ℕ) :
    (x + y + z) ^ n ≤ 3 ^ n * (x ^ n + y ^ n + z ^ n) := by
  let u := max (max x y) z
  have h : x + y + z ≤ 3 * u := by
    have hx' : x ≤ u := le_max_of_le_left (le_max_left _ _)
    have hy' : y ≤ u := le_max_of_le_left (le_max_right _ _)
    have hz' : z ≤ u := le_max_right _ _
    linarith
  refine (pow_le_pow_left₀ (by positivity) h n).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold u
  rw [max_pow_of_nonneg (le_max_of_le_left hx) hz, max_pow_of_nonneg hx hy]
  exact max_le ((max_le (le_add_of_nonneg_right (pow_nonneg hy _))
    (le_add_of_nonneg_left (pow_nonneg hx _))).trans (le_add_of_nonneg_right (pow_nonneg hz _)))
    (le_add_of_nonneg_left (add_nonneg (pow_nonneg hx _) (pow_nonneg hy _)))

theorem linear_shift_lp (q s : E) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun y => ⟪q, y + s⟫) p (stdGaussian E) := by
  simp only [inner_add_right]
  exact (IsGaussian.memLp_dual _ (innerSL ℝ q) _ hp).add (memLp_const _)

end StressTensor.Ward
end

module

public import StressTensor.Local.Precision
public import UniqueCFT.Observation.Entropy.Sum
public import UniqueCFT.Observation.GaussianBessel
import Mathlib.Tactic.Ring

/-! Compute a pairing with any spin observable by projecting it on
the Gaussian report. The same variance bound works in all dimensions. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local

open MeasureTheory ProbabilityTheory UniqueCFT.Observation
open UniqueCFT.Observation.Gaussian UniqueCFT.Observation.Mixture
open scoped RealInnerProductSpace

variable {Ω E : Type*} [Fintype Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The unmasked score at the actual state, averaged over the true noise. -/
def reading (p : Ω → ℝ) (S V : Ω → E) (i : Ω) : ℝ :=
  ∫ w, score p S V (w + S i) ∂stdGaussian E

/-- Pair a reading with a spin observable in the original finite prior. -/
def pairing (p : Ω → ℝ) (S V : Ω → E) (g : Ω → ℝ) : ℝ :=
  ∑ i, p i * (reading p S V i * g i)

variable (p : Ω → ℝ) (S V : Ω → E) (g : Ω → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)

include hp h1

theorem mean_shift_memLp (s : E) : MemLp (fun y => mean p S g (y+s)) 2 (stdGaussian E) := by
  have hu (i) : |g i| ≤ ∑ j, |g j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (g j)) (Finset.mem_univ i)
  exact MemLp.of_bound
    (((contDiff_mean p S g hp h1).continuous.comp
      (continuous_id.add (continuous_const (y := s)))).aestronglyMeasurable)
    (∑ j, |g j|) (Filter.Eventually.of_forall fun y =>
      (Real.norm_eq_abs _).trans_le (abs_mean_le p S g hp h1 hu (y + s)))

theorem mean_memLp : MemLp (mean p S g) 2 (reportLaw p S) :=
  memLp_report p S hp h1 _ (contDiff_mean p S g hp h1).continuous.measurable
    (fun i => mean_shift_memLp p S g hp h1 (S i))

theorem weighted_mean_mul (f : E → ℝ) :
    (∫ y, f y * mean p S g y ∂reportLaw p S) = ∫ y, density (p * g) S y * f y ∂stdGaussian E := by
  rw [reportLaw, (isDensity p S hp h1).integral_densityMeasure]
  unfold UniqueCFT.Observation.expectation
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [mean_eq_div, Pi.div_apply, mul_left_comm, mul_div_cancel₀ _ (density_pos p S hp h1 _).ne',
    mul_comm]

/-- The true spin pairing can be computed with its posterior mean. -/
theorem pairing_eq :
    pairing p S V g = ∫ y, score p S V y * mean p S g y ∂reportLaw p S := by
  rw [weighted_mean_mul p S g hp h1]
  have hm := (continuous_score p S V hp h1).measurable
  have hi (i) := integrable_shifted (S i) _ hm
    ((score_shift_memLp p S V hp h1 (S i)).integrable (by norm_num))
  simp only [density, Finset.sum_mul, mul_assoc, Pi.mul_apply]
  rw [integral_finsetSum _ (fun i _ => ((hi i).const_mul (g i)).const_mul (p i))]
  unfold pairing reading
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_const_mul, integral_kernel_mul_test _ _ hm]
  ring

theorem covariance_mean :
    covariance (score p S V) (mean p S g) (reportLaw p S) = pairing p S V g := by
  have := probability_report p S hp h1
  rw [covariance_eq_sub (score_memLp p S V hp h1) (mean_memLp p S g hp h1),
    integral_score_zero _ _ _ hp h1, zero_mul, sub_zero]
  exact (pairing_eq p S V g hp h1).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem weighted_score_sq (y : E) :
    density p S y * score p S V y ^ 2 ≤
      ∑ i, p i * (kernel (S i) y * ⟪V i, y-S i⟫ ^ 2) := by
  have hn := Finset.sum_nonneg (s := Finset.univ) fun i _ =>
    mul_nonneg (hp i) (mul_nonneg (kernel_pos (S i) y).le (sq_nonneg
      (⟪V i, y - S i⟫ - score p S V y)))
  have he (i : Ω) :
      p i * (kernel (S i) y * (⟪V i, y - S i⟫ - score p S V y) ^ 2) =
      p i * (kernel (S i) y * ⟪V i, y - S i⟫ ^ 2) -
        p i * (kernel (S i) y * ⟪V i, y - S i⟫) * (2 * score p S V y) +
        p i * kernel (S i) y * score p S V y ^ 2 := by ring
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← weighted_score p S V y (density_pos p S hp h1 y).ne'] at hn
  change 0 ≤ _ - _ + density p S y * score p S V y ^ 2 at hn
  linarith only [hn]

/-- A finite-sample information bound with no inverse-density moment cost. -/
theorem score_sq_le :
    (∫ y, score p S V y ^ 2 ∂reportLaw p S) ≤ ∑ i, p i * ‖V i‖ ^ 2 := by
  let F (i : Ω) (y : E) := ⟪V i, y - S i⟫ ^ 2
  have hm (i) : Measurable (F i) := by unfold F; fun_prop
  have hi (i) : Integrable (fun y => p i * (kernel (S i) y * F i y)) (stdGaussian E) := by
    apply Integrable.const_mul
    apply integrable_shifted _ _ (hm i)
    simpa only [F, add_sub_cancel_right] using integrable_inner_sq (V i)
  have h := (isDensity p S hp h1).integrable_densityMeasure_iff (fun y => score p S V y ^ 2)
  rw [reportLaw, (isDensity p S hp h1).integral_densityMeasure]
  refine (integral_mono (h.mp (score_memLp p S V hp h1).integrable_sq)
    (integrable_finsetSum _ fun i _ => hi i) (fun y => weighted_score_sq p S V hp h1 y)).trans_eq ?_
  rw [integral_finsetSum _ fun i _ => hi i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_kernel_mul_test _ _ (hm i)]
  simp only [F, add_sub_cancel_right, integral_inner_sq]

theorem score_l2_of_norm {A : ℝ} (ha : 0 ≤ A) (hv : ∀ i, ‖V i‖ ≤ A) :
    L2Bound (reportLaw p S) (score p S V) A := by
  apply L2Bound.of_integral_le (score_memLp p S V hp h1) ha
  refine (score_sq_le p S V hp h1).trans ?_
  exact (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hv i) 2) (hp i)).trans_eq
      (by rw [← Finset.sum_mul, h1, one_mul])

end StressTensor.Local
end

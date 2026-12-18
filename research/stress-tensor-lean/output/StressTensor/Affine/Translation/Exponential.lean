module

public import StressTensor.Affine.Translation.Energy
public import StressTensor.Affine.Translation.Bound

/-! Exponential moment of the residual in the true Gaussian law.
Stationarity is only used after this estimate, so the two signals need
not have the same marginal in this calculation. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open MeasureTheory ProbabilityTheory UniqueCFT.Observation
open UniqueCFT.Observation.Gaussian UniqueCFT.Observation.Mixture

variable {Ω E : Type*} [Fintype Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s K : ℝ}

/-- The cost averaged over the unnormalized posterior. -/
def exponentialCost (p : Ω → ℝ) (S T : Ω → E) (s K : ℝ) (y : E) : ℝ :=
  ∑ i, p i * (kernel (S i) y * Real.exp (energy s K (S i) (T i) y))

theorem exponential_shift (u v : E)
    (hn : IntegralBound (stdGaussian E) (fun w => Real.exp (‖w‖^2 / K)) (Real.sqrt 2)) :
    IntegralBound (stdGaussian E) (fun y => kernel u y * Real.exp (energy s K u v y))
      (Real.exp (s^2 * ‖v-u‖^2 / K) * Real.sqrt 2) := by
  let F (y : E) := Real.exp (energy s K u v y)
  have hm : Measurable F := by unfold F energy; fun_prop
  have he : IntegralBound (stdGaussian E) (fun y => F (y+u))
      (Real.exp (s^2 * ‖v-u‖^2 / K) * Real.sqrt 2) := by
    simp only [F, energy, add_sub_cancel_right, add_div, Real.exp_add]
    exact hn.scale (Real.exp_pos _).le
  exact ⟨Local.integrable_shifted u F hm he.integrable,
    (integral_kernel_mul_test u F hm).trans_le he.le⟩

theorem exponential_bound {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) {S T : Ω → E}
    (hn : IntegralBound (stdGaussian E) (fun w => Real.exp (‖w‖^2 / K)) (Real.sqrt 2))
    (hd : (∑ i, p i * Real.exp (s^2 * ‖T i - S i‖^2 / K)) ≤ Real.sqrt 2) :
    IntegralBound (stdGaussian E) (exponentialCost p S T s K) 2 := by
  refine (IntegralBound.sum
    (fun i y => p i * (kernel (S i) y * Real.exp (energy s K (S i) (T i) y)))
    (fun i => p i * (Real.exp (s^2 * ‖T i - S i‖^2 / K) * Real.sqrt 2))
    (fun i => (exponential_shift (S i) (T i) hn).scale (hp i))).relax ?_
  simp only [← mul_assoc, ← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (by norm_num))

/-- The second moment of the low change of law is paid by fourth
and inverse fourth moments relative to the same pure noise. -/
theorem ratio_bound {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {r t : X → ℝ} {B : ℝ} (hr : ∀ x, 0 < r x)
    (mr : Measurable r) (mt : Measurable t) (hb : RpowBound μ t 4 B)
    (hi : RpowBound μ r (-4) B) :
    IntegralBound μ (fun x => r x * (t x / r x)^2) (1 + B + B) := by
  refine (((IntegralBound.constant μ 1).add (IntegralBound.fourth hb)).add (IntegralBound.inv_fourth hi hr)).mono
    (mr.mul ((mt.div mr).pow_const _)) (fun x => mul_nonneg (hr x).le (sq_nonneg _)) ?_
  intro x
  have h : r x * (t x / r x)^2 = (t x)^2 * (r x)⁻¹ := by
    have := (hr x).ne'
    field_simp
  rw [h]
  nlinarith only [sq_nonneg ((t x)^2 - (r x)⁻¹), sq_nonneg (1 - ((r x)⁻¹)^2),
    sq_nonneg ((t x)^2), sq_nonneg (((r x)⁻¹)^2)]

end StressTensor.Affine.Translation
end

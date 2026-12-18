module

public import StressTensor.Affine.Translation.Exponential

/-! A one-step low-frequency displacement is controlled under an input
law that need not be the law used in computing the score. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open MeasureTheory ProbabilityTheory UniqueCFT.Observation
open UniqueCFT.Observation.Gaussian UniqueCFT.Observation.Mixture

variable {Ω E : Type*} [Fintype Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : Ω → ℝ} {s K H B : ℝ}

/-- Posterior cost at the first endpoint. -/
def endpoint (p : Ω → ℝ) (S T : Ω → E) (y : E) :=
  ∑ i, posterior p S y i * remainder (S i) (T i) y

private theorem term_bound (hs : 1 ≤ s) (hk : 1 ≤ K) (hh : 1 ≤ H)
    (u v y : E) (r : ℝ) (hr : 0 ≤ r) :
    r * remainder u v y ≤ K^2/s^2 *
      (4 * H^2 * r + 128 * Real.exp (-(H/4)) * (r^2 + Real.exp (energy s K u v y))) := by
  refine (mul_le_mul_of_nonneg_left (remainder_le hs hk u v y) hr).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (polynomial_cut (by unfold energy; positivity) hr hh) (by positivity)

/-- The only exponential cost is a moment of the signal increment and
of one centered noise. No exponential moment of the full signal norm
is inserted. -/
theorem endpoint_bound (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hs : 1 ≤ s) (hk : 1 ≤ K) (hh : 1 ≤ H) (S T : Ω → E) (y : E)
    (a : ℝ) (ha : 0 ≤ a) :
    a * endpoint p S T y ≤ K^2/s^2 * (4*H^2*a + 128 * Real.exp (-(H/4)) *
      (density p S y * (a / density p S y)^2 + exponentialCost p S T s K y)) := by
  let r := a / density p S y
  let q := fun i => p i * kernel (S i) y
  have hr : 0 ≤ r := div_nonneg ha (density_pos p S hp h1 y).le
  have hq : ∑ i, q i = density p S y := rfl
  have he : density p S y * r = a := mul_div_cancel₀ _ (density_pos p S hp h1 y).ne'
  have ht (i : Ω) :
      a * (posterior p S y i * remainder (S i) (T i) y) ≤
      K^2/s^2 * (4*H^2*(q i*r) + 128 * Real.exp (-(H/4)) *
        (q i*r^2 + p i * (kernel (S i) y * Real.exp (energy s K (S i) (T i) y)))) := by
    have hv := mul_le_mul_of_nonneg_left (term_bound hs hk hh (S i) (T i) y r hr)
      (show 0 ≤ q i from mul_nonneg (hp _) (kernel_pos _ _).le)
    have hw : a * posterior p S y i = q i * r := by
      change a * (q i / density p S y) = q i * (a / density p S y)
      ring
    rw [← mul_assoc, hw]
    unfold q at hv ⊢
    linarith only [hv]
  unfold endpoint
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i _ => ht i)).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hq, he]
  rfl

/-- The bound at one endpoint after integration. -/
def endpointCost (s K H B : ℝ) :=
  K^2/s^2 * (4*H^2 * 1 + 128 * Real.exp (-(H/4)) * (1 + B + B + 2))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem endpoint_integral (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hs : 1 ≤ s) (hk : 1 ≤ K) (hh : 1 ≤ H) {S T U : Ω → E}
    (hn : IntegralBound (stdGaussian E) (fun w => Real.exp (‖w‖^2 / K)) (Real.sqrt 2))
    (hd : (∑ i, p i * Real.exp (s^2 * ‖T i - S i‖^2 / K)) ≤ Real.sqrt 2)
    (hu : RpowBound (stdGaussian E) (density p U) 4 B)
    (hi : RpowBound (stdGaussian E) (density p S) (-4) B) :
    IntegralBound (Local.reportLaw p U) (endpoint p S T) (endpointCost s K H B) := by
  have hx := exponential_bound hp hn hd
  have hr := ratio_bound (density_pos p S hp h1)
    (continuous_density p S).measurable (continuous_density p U).measurable hu hi
  have ha := isDensity p U hp h1
  have hc := ((IntegralBound.of_isDensity ha).scale (sq_nonneg H |>.trans
    (show H^2 ≤ 4*H^2 by nlinarith))).add
    ((hr.add hx).scale (show 0 ≤ 128 * Real.exp (-(H/4)) by positivity))
  apply IntegralBound.under_density ha
  refine (hc.scale (show 0 ≤ K^2/s^2 by positivity)).mono ?_ ?_
    (fun y => endpoint_bound hp h1 hs hk hh S T y _ (density_pos p U hp h1 y).le)
  · apply (continuous_density p U).measurable.mul
    refine Finset.measurable_sum _ fun i _ => (measurable_posterior p S i).mul ?_
    unfold remainder changeLog
    fun_prop
  · intro y
    exact mul_nonneg (density_pos p U hp h1 y).le (Finset.sum_nonneg fun i _ =>
      mul_nonneg (posterior_nonneg p S hp h1 y i) (remainder_nonneg _ _ _))

end StressTensor.Affine.Translation
end

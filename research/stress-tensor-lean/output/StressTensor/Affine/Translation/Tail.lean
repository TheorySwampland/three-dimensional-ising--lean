module

public import StressTensor.Affine.Translation.Overlap
public import UniqueCFT.Observation.MixtureReplica

/-! Transfer an exponential overlap bound to the low-report posterior.
The actual and model signals need not agree. The change-of-law price is
kept on the exponentially small tail of the high-mode overlap. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open MeasureTheory ProbabilityTheory UniqueCFT.Observation
open UniqueCFT.Observation.Gaussian UniqueCFT.Observation.Mixture
open scoped RealInnerProductSpace

variable {Ω E F : Type*} [Fintype Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {δ t : ℝ}

private lemma exp_small {x : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (ht : 8 * order ≤ t) :
    Real.exp (order*x) - 1 ≤ (order * Real.exp order) * δ +
      Real.exp (-(t*δ/8)) * Real.exp (t/4*x) := by
  have hc := zero_lt_one.trans_le order_one
  rcases le_total x δ with hs|hs
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(order*x)))
      (Real.exp_pos (order*x)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    have he := mul_le_mul hs (Real.exp_le_exp.mpr
      (mul_le_of_le_one_right hc.le (hs.trans hd'))) (Real.exp_pos _).le hd
    linarith only [h, mul_le_mul_of_nonneg_left he hc.le]
  apply le_add_of_nonneg_of_le (by positivity)
  rw [← Real.exp_add]
  apply (sub_le_self _ zero_le_one).trans
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_right ht hx
  have ht' : 0 ≤ t := by linarith
  linarith only [h₁, mul_le_mul_of_nonneg_left hs ht']

private lemma price {a b : ℝ} (hb : 0 < b) (x : ℝ) :
    a * Real.exp (t/4*|x|) ≤ a^4 + b⁻¹^4 + b*b*Real.exp (t/2*|x|) := by
  let z := Real.exp (t/4*|x|)
  have he : z^2 = Real.exp (t/2*|x|) := by
    rw [show t/2*|x| = t/4*|x|+t/4*|x| by ring, Real.exp_add]
    exact sq _
  have h : a * Real.exp (t/4*|x|) = (a * b⁻¹) * (b*z) := by
    change a * z = _
    field_simp
  rw [h, ← he]
  nlinarith only [sq_nonneg (a*b⁻¹-b*z), sq_nonneg (a^2-b⁻¹^2), sq_nonneg (a*b⁻¹),
    sq_nonneg (b*z)]

def tailWeight (t : ℝ) (T : Ω → F) (i j : Ω) := Real.exp (t/2*|⟪T i, T j⟫|)

/-- This cancellation only uses the model posterior's normalization.
The actual input contributes a distinct scalar density a. -/
theorem excess_point {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (S : Ω → E) (T : Ω → F) (hd : 0 ≤ δ) (hd' : δ ≤ 1) (ht : 8 * order ≤ t)
    (y : E) {a : ℝ} (ha : 0 ≤ a) :
    a * excess (posterior p S y) T ≤
      (order * Real.exp order) * δ * a + Real.exp (-(t*δ/8)) *
        (a^4 + (density p S y)⁻¹^4 + weightedPair p p S S (tailWeight t T) y) := by
  let q := posterior p S y
  have hq : ∀ i, 0 ≤ q i := posterior_nonneg p S hp h1 y
  have hq1 : ∑ i, q i = 1 := sum_posterior p S hp h1 y
  let b := density p S y
  have hb : 0 < b := density_pos p S hp h1 y
  have aux (x : ℝ) :
      a * (Real.exp (order*|x|) - 1) ≤ (order * Real.exp order)*δ*a +
        Real.exp (-(t*δ/8)) * (a^4 + b⁻¹^4 + b*b*Real.exp (t/2*|x|)) := by
    have h := mul_le_mul_of_nonneg_left (exp_small (abs_nonneg x) hd hd' ht) ha
    have g := mul_le_mul_of_nonneg_left (price (t := t) (a := a) hb x) (Real.exp_pos (-(t*δ/8))).le
    linarith only [h, g]
  have hw := density_mul_replica p p S S (tailWeight t T) hp h1 hp h1 y
  rw [← hw]
  let c := order * Real.exp order * δ * a
  let d := Real.exp (-(t*δ/8))
  let u := a^4 + b⁻¹^4
  have h (i j : Ω) :
      a * (q i * q j * (Real.exp (order * |⟪T i, T j⟫|) - 1)) ≤
      (c + d * u) * (q i * q j) + d * (b*b * (q i * q j * tailWeight t T i j)) := by
    have hy := mul_le_mul_of_nonneg_left (aux ⟪T i, T j⟫) (mul_nonneg (hq i) (hq j))
    unfold c d u tailWeight
    linarith only [hy]
  unfold excess
  simp only [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j).trans_eq ?_
  change _ = c + d * (u + b*b * pairMean q q (tailWeight t T))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hq1,
    mul_one, pairMean]
  ring

/-- Bound for the unnormalized exceptional cost. Both replicas are
weighted by a single low likelihood each before integrating. -/
theorem tail_integral [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) {S : Ω → E} {T : Ω → F} {B J : ℝ}
    (hl : (∑ i, ∑ j, p i * p j * Real.exp (2 * ⟪S i,S j⟫)) ≤ B)
    (ht : (∑ i, ∑ j, p i * p j * Real.exp (t * |⟪T i,T j⟫|)) ≤ J) :
    IntegralBound (stdGaussian E) (weightedPair p p S S (tailWeight t T)) (B+J) := by
  refine ⟨integrable_weightedPair _ _ _ _ _, ?_⟩
  rw [integral_weightedPair]
  refine le_trans ?_ (add_le_add hl ht)
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [mul_assoc, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hp i) (hp j))
  let u := ⟪S i, S j⟫
  let v := t/2 * |⟪T i,T j⟫|
  have he : Real.exp (2*u) = Real.exp u ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have he' : Real.exp (t * |⟪T i,T j⟫|) = Real.exp v ^ 2 := by
    rw [sq, ← Real.exp_add, show v + v = t * |⟪T i,T j⟫| by unfold v; ring]
  rw [he', he]
  change Real.exp v * Real.exp u ≤ _
  nlinarith only [sq_nonneg (Real.exp u - Real.exp v), sq_nonneg (Real.exp u),
    sq_nonneg (Real.exp v)]

theorem excess_nonneg {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (T : Ω → F) :
    0 ≤ excess p T := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hp i) (hp j)) (sub_nonneg.mpr ?_)
  exact Real.one_le_exp_iff.mpr (mul_nonneg (zero_le_one.trans order_one) (abs_nonneg _))

def excessCost (δ t B J : ℝ) :=
  order * Real.exp order * δ + Real.exp (-(t*δ/8)) * (B+B+(B+J))

/-- An integrated version of the high-density estimate. No exceptional
set of low reports has to be selected. -/
theorem posterior_excess [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    {S U : Ω → E} {T : Ω → F} {B J : ℝ}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (ht : 8 * order ≤ t)
    (ha : RpowBound (stdGaussian E) (density p U) 4 B)
    (hi : RpowBound (stdGaussian E) (density p S) (-4) B)
    (hl : (∑ i, ∑ j, p i * p j * Real.exp (2 * ⟪S i,S j⟫)) ≤ B)
    (hw : (∑ i, ∑ j, p i * p j * Real.exp (t * |⟪T i,T j⟫|)) ≤ J) :
    IntegralBound (Local.reportLaw p U) (fun y => excess (posterior p S y) T)
      (excessCost δ t B J) := by
  have hc := zero_lt_one.trans_le order_one
  have hdU := isDensity p U hp h1
  have a := (IntegralBound.of_isDensity hdU).scale
    (show 0 ≤ order * Real.exp order * δ by positivity)
  have b := (((IntegralBound.fourth ha).add (IntegralBound.inv_fourth hi
    (density_pos p S hp h1))).add (tail_integral hp hl hw)).scale
      (Real.exp_pos (-(t*δ/8))).le
  rw [mul_one] at a
  apply IntegralBound.under_density hdU
  refine (a.add b).mono ?_ ?_ (fun y => excess_point hp h1 S T hd hd' ht y
    (density_pos p U hp h1 y).le)
  · exact (continuous_density p U).measurable.mul
      (continuous_replica p p S S (fun i j => Real.exp (order * |⟪T i,T j⟫|) - 1)
        hp h1 hp h1).measurable
  · intro y
    exact mul_nonneg (density_pos p U hp h1 y).le
      (excess_nonneg (posterior_nonneg p S hp h1 y) _)

end StressTensor.Affine.Translation
end

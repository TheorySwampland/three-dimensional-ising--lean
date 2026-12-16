module

public import IsingI.PositiveCurrent.Component

/-! Positivity of connected moments in the doubled interaction.
The occupied-edge factor need not be positive at each spin configuration.
Its two Fourier coefficients are nonnegative, so adjoining such an edge
preserves positivity of every spin monomial. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

open Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

open FiniteSpin

omit [Fintype E] in
private theorem activity_monomial_nonneg (D : Finset V) (U : Finset E)
    (f : V → ℝ) (h : ℝ) (hf : ∀ i, 0 ≤ f i) (hh : 0 ≤ h) (p : V → ℕ) :
    0 ≤ ∑ σ : V → Bool, (∏ e ∈ U, g.edgeActivity e σ) *
      Real.exp (2*h * fieldY D f σ) * monomial p σ := by
  induction U using Finset.induction_on generalizing p with
  | empty =>
    have hn := numerator_nonneg D (fun i => Pi.single i (1 : ℕ))
      (fun i => 2*h * f i) (fun i _ => mul_nonneg (by positivity) (hf i)) p
    simp only [numerator, boltzmann, monomial_single, mul_assoc] at hn
    simpa only [Finset.prod_empty, one_mul, fieldY, Finset.mul_sum, DSS.sgn, sign, mul_assoc] using hn
  | insert e U he ih =>
    let r := 2 * g.coupling e
    let q := edgeExponents g.left g.right e
    have hr : 0 ≤ r := mul_nonneg (by norm_num) (g.nonneg e)
    have heq (σ : V → Bool) :
        g.edgeActivity e σ = (Real.cosh r - 1) + Real.sinh r * monomial q σ := by
      have hm : g.edgeActivity e σ = Real.exp (r * monomial q σ) - 1 := by
        simp only [edgeActivity, q, r, edgeExponents, monomial_add, monomial_single,
          DSS.sgn, sign, mul_assoc]
      rw [hm, exp_mul_monomial]
      ring
    refine le_trans (add_nonneg
      (mul_nonneg (sub_nonneg.mpr (Real.one_le_cosh r)) (ih p))
      (mul_nonneg (Real.sinh_nonneg_iff.mpr hr) (ih (q + p)))) (le_of_eq ?_)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.prod_insert he, heq, monomial_add]
    ring

omit [Fintype E] in
private theorem activity_pow_nonneg (D : Finset V) (U : Finset E)
    (f : V → ℝ) (h : ℝ) (hf : ∀ i, 0 ≤ f i) (hh : 0 ≤ h) (n : ℕ) (p : V → ℕ) :
    0 ≤ ∑ σ : V → Bool, (∏ e ∈ U, g.edgeActivity e σ) *
      Real.exp (2*h * fieldY D f σ) * fieldY D f σ ^ n * monomial p σ := by
  induction n generalizing p with
  | zero =>
    simpa only [pow_zero, mul_one] using g.activity_monomial_nonneg D U f h hf hh p
  | succ n ih =>
    refine le_trans (Finset.sum_nonneg (s := D)
      (fun i _ => mul_nonneg (hf i) (ih (Pi.single i 1 + p)))) (le_of_eq ?_)
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    rw [pow_succ]
    unfold fieldY
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [monomial_add, monomial_single]
    unfold DSS.sgn sign
    ring

/-- Nonnegative fields preserve nonnegativity after conditioning on any
occupied edge set and summing the spins. -/
theorem connMoment_nonneg (f : V → ℝ) (h : ℝ) (hf : ∀ i, 0 ≤ f i) (hh : 0 ≤ h)
    (n : ℕ) : 0 ≤ g.connMoment f h n := by
  intro D
  apply Finset.sum_nonneg
  intro U _
  refine div_nonneg ?_ (by positivity)
  simpa only [monomial_zero, mul_one] using g.activity_pow_nonneg D U f h hf hh n 0

omit [DecidableEq E] in
theorem connMoment_empty (f : V → ℝ) (h : ℝ) (n : ℕ) :
    g.connMoment f h (n + 1) ∅ = 0 := by
  simp [connMoment, spinAvg, fieldY]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end

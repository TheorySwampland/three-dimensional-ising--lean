module

public import NonzeroQFT.Griffiths

/-! Finite-spin domination by the corresponding ferromagnetic interaction. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

open scoped BigOperators

variable {V E : Type*} [Fintype V]

private theorem boltzmann_mul_multiplySpins (S : Finset E) (term : E → V → ℕ)
    (k K : E → ℝ) (σ τ : V → Bool) :
    boltzmann S term K σ * boltzmann S term k (multiplySpins σ τ) =
      boltzmann S term (fun e => K e + k e * monomial (term e) τ) σ := by
  unfold boltzmann
  rw [← Real.exp_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [monomial_multiply]
  ring

variable [DecidableEq V]

private theorem mul_expectation_le_of_abs_coupling_le (S : Finset E) (term : E → V → ℕ)
    (k K : E → ℝ) (h : ∀ e ∈ S, |k e| ≤ K e) (p : V → ℕ) (c : ℝ) (hc : |c| ≤ 1) :
    c * expectation S term k p ≤ expectation S term K p := by
  classical
  have hnonneg : 0 ≤ ∑ σ : V → Bool, ∑ τ : V → Bool,
      (boltzmann S term K σ * boltzmann S term k τ) * (monomial p σ - c * monomial p τ) := by
    have hdup (σ : V → Bool) :
        (∑ τ : V → Bool,
          (boltzmann S term K σ * boltzmann S term k τ) * (monomial p σ - c * monomial p τ)) =
        ∑ τ : V → Bool, (1 - c * monomial p τ) *
          (boltzmann S term (fun e => K e + k e * monomial (term e) τ) σ * monomial p σ) := by
      rw [← Fintype.sum_bijective (multiplySpins σ)
        (multiplySpins_involutive σ).bijective _ _ (fun _ => rfl)]
      apply Finset.sum_congr rfl
      intro τ _
      rw [boltzmann_mul_multiplySpins, monomial_multiply]
      ring
    simp_rw [hdup]
    rw [Finset.sum_comm]
    apply Finset.sum_nonneg
    intro τ _
    rw [← Finset.mul_sum]
    have hfactor : 0 ≤ 1 - c * monomial p τ := by
      apply sub_nonneg.mpr
      calc
        _ ≤ |c * monomial p τ| := le_abs_self _
        _ = |c| := by rw [abs_mul, monomial_abs, mul_one]
        _ ≤ 1 := hc
    apply mul_nonneg hfactor (numerator_nonneg S term _ ?_ p)
    intro e he
    have hn := neg_abs_le (k e * monomial (term e) τ)
    rw [abs_mul, monomial_abs, mul_one] at hn
    linarith only [h e he, hn]
  have hprod (f g : (V → Bool) → ℝ) :
      (∑ σ, f σ) * (∑ τ, g τ) = ∑ σ, ∑ τ, f σ * g τ := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hdiff : (∑ σ : V → Bool, ∑ τ : V → Bool,
      (boltzmann S term K σ * boltzmann S term k τ) * (monomial p σ - c * monomial p τ)) =
      numerator S term K p * numerator S term k 0 - c * (numerator S term K 0 * numerator S term k p) := by
    simp only [numerator, hprod, monomial_zero, mul_one, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    ring
  rw [hdiff] at hnonneg
  unfold expectation
  rw [← mul_div_assoc]
  exact (div_le_div_iff₀ (partition_pos S term k) (partition_pos S term K)).mpr
    (by linarith only [hnonneg])

/-- A Gibbs spin moment with signed interactions is dominated in absolute value
by the same moment with couplings that dominate their absolute values. -/
theorem abs_expectation_le_of_abs_coupling_le (S : Finset E) (term : E → V → ℕ)
    (k K : E → ℝ) (h : ∀ e ∈ S, |k e| ≤ K e) (p : V → ℕ) :
    |expectation S term k p| ≤ expectation S term K p := by
  apply abs_le.mpr
  constructor
  · have hn := mul_expectation_le_of_abs_coupling_le S term k K h p (-1) (by norm_num)
    linarith only [hn]
  · simpa only [one_mul] using
      mul_expectation_le_of_abs_coupling_le S term k K h p 1 (by norm_num)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
end

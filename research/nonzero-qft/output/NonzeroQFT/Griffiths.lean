module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Finite zero-field Griffiths inequalities via the high-temperature expansion
and the duplicate-spin argument. The mathematical source is Friedli and Velenik,
*Statistical Mechanics of Lattice Systems*, Theorem 3.49. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit
namespace FiniteSpin

open scoped BigOperators

variable {V E : Type*} [Fintype V]

/-- The real sign represented by one Boolean spin. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- Spin monomials allow repeated sites, by storing the exponent at each site. -/
def monomial (p : V → ℕ) (σ : V → Bool) : ℝ :=
  ∏ i, sign (σ i) ^ p i

theorem monomial_add (p q : V → ℕ) (σ : V → Bool) :
    monomial (p + q) σ = monomial p σ * monomial q σ := by
  simp [monomial, pow_add, Finset.prod_mul_distrib]

/-- Every spin monomial has absolute value one. -/
theorem monomial_abs (p : V → ℕ) (σ : V → Bool) :
    |monomial p σ| = 1 := by
  simp only [monomial, Finset.abs_prod, abs_pow]
  apply Finset.prod_eq_one
  intro i _
  cases σ i <;> simp [sign]

@[simp] theorem monomial_zero (σ : V → Bool) : monomial 0 σ = 1 := by
  simp [monomial]

theorem monomial_sum (S : Finset E) (p : E → V → ℕ) (σ : V → Bool) :
    monomial (∑ e ∈ S, p e) σ = ∏ e ∈ S, monomial (p e) σ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert e S he ih => simp [he, monomial_add, ih]

variable [DecidableEq V]

private theorem monomial_sum_nonneg (p : V → ℕ) :
    0 ≤ ∑ σ : V → Bool, monomial p σ := by
  classical
  unfold monomial
  rw [← Fintype.prod_sum (κ := fun _ : V => Bool) (fun i b => sign b ^ p i)]
  apply Finset.prod_nonneg
  intro i _
  rw [Fintype.sum_bool]
  simp only [sign, Bool.false_eq_true, ↓reduceIte, one_pow]
  rcases (Nat.even_or_odd (p i)) with hp | hp
  · simp [hp.neg_one_pow]
  · simp [hp.neg_one_pow]

omit [DecidableEq V] in
theorem exp_mul_monomial (c : ℝ) (p : V → ℕ) (σ : V → Bool) :
    Real.exp (c * monomial p σ) =
      Real.cosh c + Real.sinh c * monomial p σ := by
  have h := monomial_abs p σ
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h with hpos | hneg
  · rw [hpos, mul_one, mul_one, Real.cosh_add_sinh]
  · rw [hneg, mul_neg_one, mul_neg_one, ← sub_eq_add_neg, Real.cosh_sub_sinh]

/-- Partition weight for a finite family of monomial interactions. -/
def boltzmann (S : Finset E) (term : E → V → ℕ) (k : E → ℝ) (σ : V → Bool) : ℝ :=
  Real.exp (∑ e ∈ S, k e * monomial (term e) σ)

/-- Unnormalized Gibbs moment of a spin monomial. -/
def numerator (S : Finset E) (term : E → V → ℕ) (k : E → ℝ) (p : V → ℕ) : ℝ :=
  ∑ σ : V → Bool, boltzmann S term k σ * monomial p σ

private theorem numerator_insert [DecidableEq E] (S : Finset E) (term : E → V → ℕ)
    (k : E → ℝ) (e : E) (he : e ∉ S) (p : V → ℕ) :
    numerator (insert e S) term k p =
      Real.cosh (k e) * numerator S term k p +
      Real.sinh (k e) * numerator S term k (p + term e) := by
  unfold numerator
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [boltzmann, Finset.sum_insert he, Real.exp_add, exp_mul_monomial,
    monomial_add]
  ring

/-- The unnormalized first Griffiths inequality at arbitrary nonnegative couplings. -/
theorem numerator_nonneg (S : Finset E) (term : E → V → ℕ)
    (k : E → ℝ) (hk : ∀ e ∈ S, 0 ≤ k e) (p : V → ℕ) :
    0 ≤ numerator S term k p := by
  classical
  induction S using Finset.induction_on generalizing p with
  | empty =>
    simpa [numerator, boltzmann] using monomial_sum_nonneg p
  | insert e S he ih =>
    rw [numerator_insert S term k e he p]
    have hkS (d : E) (hd : d ∈ S) := hk d (Finset.mem_insert_of_mem hd)
    exact add_nonneg (mul_nonneg (Real.cosh_pos _).le (ih hkS _))
      (mul_nonneg (Real.sinh_nonneg_iff.mpr (hk e (Finset.mem_insert_self e S)))
        (ih hkS _))

/-- Pointwise multiplication of the real signs represented by two spin configurations. -/
def multiplySpins (σ τ : V → Bool) : V → Bool :=
  fun i => !(Bool.xor (σ i) (τ i))

private theorem sign_multiply (a b : Bool) :
    sign (!(Bool.xor a b)) = sign a * sign b := by
  cases a <;> cases b <;> norm_num [sign, Bool.xor]

omit [Fintype V] [DecidableEq V] in
theorem multiplySpins_involutive (σ : V → Bool) :
    Function.Involutive (multiplySpins σ) := by
  intro τ
  funext i
  cases hs : σ i <;> cases ht : τ i <;> simp [multiplySpins, hs, ht, Bool.xor]

omit [DecidableEq V] in
theorem monomial_multiply (p : V → ℕ) (σ τ : V → Bool) :
    monomial p (multiplySpins σ τ) = monomial p σ * monomial p τ := by
  simp [monomial, multiplySpins, sign_multiply, mul_pow, Finset.prod_mul_distrib]

omit [DecidableEq V] in
private theorem weight_multiply (S : Finset E) (term : E → V → ℕ)
    (k : E → ℝ) (σ τ : V → Bool) :
    boltzmann S term k σ * boltzmann S term k (multiplySpins σ τ) =
      boltzmann S term (fun e => k e * (1 + monomial (term e) τ)) σ := by
  unfold boltzmann
  rw [← Real.exp_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [monomial_multiply]
  ring

private theorem duplicate_nonneg (S : Finset E) (term : E → V → ℕ)
    (k : E → ℝ) (hk : ∀ e ∈ S, 0 ≤ k e) (p q : V → ℕ) :
    0 ≤ ∑ σ : V → Bool, ∑ τ : V → Bool,
      (boltzmann S term k σ * boltzmann S term k τ) *
        (monomial p σ * (monomial q σ - monomial q τ)) := by
  -- Replacing the second spin configuration by its product with the first
  -- leaves each coupling unchanged up to a factor of zero or two.
  have inner (σ : V → Bool) :
      (∑ τ : V → Bool, (boltzmann S term k σ * boltzmann S term k τ) *
          (monomial p σ * (monomial q σ - monomial q τ))) =
        ∑ τ : V → Bool, (1 - monomial q τ) *
          (boltzmann S term (fun e => k e * (1 + monomial (term e) τ)) σ *
            monomial (p + q) σ) := by
    rw [← Fintype.sum_bijective (multiplySpins σ)
      (multiplySpins_involutive σ).bijective _ _ (fun _ => rfl)]
    apply Finset.sum_congr rfl
    intro τ _
    rw [weight_multiply, monomial_multiply, monomial_add]
    ring
  simp_rw [inner]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro τ _
  rw [← Finset.mul_sum]
  apply mul_nonneg (sub_nonneg.mpr ((le_abs_self _).trans_eq (monomial_abs q τ)))
  apply numerator_nonneg
  intro e he
  exact mul_nonneg (hk e he) (by
    have h := (neg_abs_le (monomial (term e) τ))
    rw [monomial_abs] at h
    linarith)

/-- The unnormalized second Griffiths inequality. -/
theorem numerator_mul_le (S : Finset E) (term : E → V → ℕ)
    (k : E → ℝ) (hk : ∀ e ∈ S, 0 ≤ k e) (p q : V → ℕ) :
    numerator S term k p * numerator S term k q ≤
      numerator S term k (0 : V → ℕ) * numerator S term k (p + q) := by
  have h := duplicate_nonneg S term k hk p q
  have heq : (∑ σ : V → Bool, ∑ τ : V → Bool,
      (boltzmann S term k σ * boltzmann S term k τ) *
        (monomial p σ * (monomial q σ - monomial q τ))) =
      numerator S term k (p + q) * numerator S term k (0 : V → ℕ) -
        numerator S term k p * numerator S term k q := by
    have mul_eq_double_sum (f g : (V → Bool) → ℝ) :
        (∑ σ, f σ) * (∑ τ, g τ) = ∑ σ, ∑ τ, f σ * g τ := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    simp only [numerator, mul_eq_double_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    rw [monomial_add, monomial_zero, mul_one]
    ring
  rw [heq] at h
  linarith

/-- A normalized finite-volume Gibbs moment. -/
def expectation (S : Finset E) (term : E → V → ℕ) (k : E → ℝ) (p : V → ℕ) : ℝ :=
  numerator S term k p / numerator S term k (0 : V → ℕ)

theorem partition_pos (S : Finset E) (term : E → V → ℕ) (k : E → ℝ) :
    0 < numerator S term k (0 : V → ℕ) := by
  simp only [numerator, monomial_zero, mul_one]
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private theorem expectation_le_insert [DecidableEq E] (S : Finset E)
    (term : E → V → ℕ) (k : E → ℝ) (e : E) (he : e ∉ S)
    (hS : ∀ d ∈ S, 0 ≤ k d) (hk : 0 ≤ k e) (p : V → ℕ) :
    expectation S term k p ≤ expectation (insert e S) term k p := by
  unfold expectation
  apply (div_le_div_iff₀ (partition_pos S term k)
    (partition_pos (insert e S) term k)).2
  rw [numerator_insert S term k e he p, numerator_insert S term k e he 0, zero_add]
  have hgks := numerator_mul_le S term k hS p (term e)
  have h := mul_le_mul_of_nonneg_left hgks (Real.sinh_nonneg_iff.mpr hk)
  linarith only [h]

/-- Adding ferromagnetic interactions increases every spin-product moment. -/
theorem expectation_mono {S T : Finset E} (hst : S ⊆ T) (term : E → V → ℕ)
    (k : E → ℝ) (hk : ∀ e ∈ T, 0 ≤ k e) (p : V → ℕ) :
    expectation S term k p ≤ expectation T term k p := by
  classical
  have add (D : Finset E) (hK : ∀ e ∈ S ∪ D, 0 ≤ k e) :
      expectation S term k p ≤ expectation (S ∪ D) term k p := by
    induction D using Finset.induction_on with
    | empty => simp
    | insert e D he ih =>
      rw [Finset.union_insert] at hK ⊢
      have hD (d : E) (hd : d ∈ S ∪ D) := hK d (Finset.mem_insert_of_mem hd)
      by_cases he' : e ∈ S ∪ D
      · simpa only [Finset.insert_eq_of_mem he'] using ih hD
      · exact (ih hD).trans (expectation_le_insert _ term k e he' hD
          (hK e (Finset.mem_insert_self e _)) p)
  have heq : S ∪ (T \ S) = T := Finset.union_sdiff_of_subset hst
  have hK : ∀ e ∈ S ∪ (T \ S), 0 ≤ k e := by simpa only [heq] using hk
  simpa only [heq] using add (T \ S) hK

end FiniteSpin
end ConstructiveQFT.Model.Ising3D.ScalingLimit

module

public import NonzeroQFT.Griffiths
public import Mathlib.Data.ZMod.Basic

/-! A finite expansion of two Gibbs numerators into weighted colorings of edge copies.
The per-edge multiplicity is at most two, and the weight is independent of the coloring. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit
namespace FiniteSpin

open scoped BigOperators
open Classical

variable {V E : Type*} [Fintype V]

/-- Coefficients of the doubled interaction weight as a polynomial in the sum of two signs. -/
def currentCoefficient (k : ℝ) (n : Fin 3) : ℝ :=
  ![1, Real.cosh k * Real.sinh k, Real.sinh k ^ 2 / 2] n

theorem currentCoefficient_nonneg {k : ℝ} (hk : 0 ≤ k) (n : Fin 3) :
    0 ≤ currentCoefficient k n := by
  fin_cases n
  · exact zero_le_one
  · exact mul_nonneg (Real.cosh_pos k).le (Real.sinh_nonneg_iff.mpr hk)
  · exact div_nonneg (sq_nonneg _) (by norm_num)

private theorem exp_eq_sum_current (k : ℝ) (p : V → ℕ) (σ τ : V → Bool) :
    Real.exp (k * (monomial p σ + monomial p τ)) =
      ∑ n : Fin 3, currentCoefficient k n * (monomial p σ + monomial p τ) ^ n.val := by
  have sq (η : V → Bool) : monomial p η ^ 2 = 1 := by
    rw [← sq_abs, monomial_abs, one_pow]
  have hσsq := sq σ
  have hτsq := sq τ
  rw [mul_add, Real.exp_add, exp_mul_monomial, exp_mul_monomial]
  simp [Fin.sum_univ_succ, currentCoefficient]
  linear_combination Real.cosh_sq_sub_sinh_sq k -
    Real.sinh k ^ 2 / 2 * hσsq - Real.sinh k ^ 2 / 2 * hτsq

/-- The spin sum vanishes as soon as one site has an odd exponent. -/
private theorem sum_monomial_eq [DecidableEq V] (p : V → ℕ) :
    (∑ σ : V → Bool, monomial p σ) =
      if ∀ v, Even (p v) then (2 : ℝ) ^ Fintype.card V else 0 := by
  unfold monomial
  rw [← Fintype.prod_sum (κ := fun _ : V => Bool) (fun v b => sign b ^ p v)]
  by_cases h : ∀ v, Even (p v)
  · rw [ite_eq_left h]
    calc
      (∏ v, ∑ b : Bool, sign b ^ p v) = ∏ _ : V, (2 : ℝ) := by
        apply Finset.prod_congr rfl
        intro v _
        norm_num [Fintype.sum_bool, sign, (h v).neg_one_pow]
      _ = _ := by simp
  · rw [ite_eq_right h]
    obtain ⟨v, hv⟩ := not_forall.mp h
    have hvOdd : Odd (p v) := (Nat.even_or_odd (p v)).resolve_left hv
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    norm_num [Fintype.sum_bool, sign, hvOdd.neg_one_pow]

/-- A sum of two exponent vectors survives the spin sum when their parities match. -/
private theorem sum_monomial_add_eq [DecidableEq V] (p q : V → ℕ) :
    (∑ σ : V → Bool, monomial (p + q) σ) =
      if ∀ v, p v % 2 = q v % 2 then (2 : ℝ) ^ Fintype.card V else 0 := by
  rw [sum_monomial_eq]
  have hParity : (∀ v, Even ((p + q) v)) ↔ ∀ v, p v % 2 = q v % 2 := by
    simp only [Pi.add_apply, Nat.even_iff]
    constructor <;> intro h v <;> have hv := h v <;> omega
  simp only [hParity]

/-- A multiplicity assigns zero, one, or two distinguishable copies to each edge. -/
abbrev CurrentCopy (n : E → Fin 3) := Σ e : E, Fin (n e).val

variable [Fintype E]

/-- Weight of an edge multiplicity in the doubled expansion. -/
def currentWeight (k : E → ℝ) (n : E → Fin 3) : ℝ :=
  ∏ e, currentCoefficient (k e) (n e)

theorem currentWeight_nonneg (k : E → ℝ) (hk : ∀ e, 0 ≤ k e) (n : E → Fin 3) :
    0 ≤ currentWeight k n :=
  Finset.prod_nonneg fun e _ => currentCoefficient_nonneg (hk e) (n e)

/-- At each vertex, the interaction degree contributed by the copies of one color. -/
def currentDegree (term : E → V → ℕ) {n : E → Fin 3}
    (c : CurrentCopy n → ZMod 2) (b : ZMod 2) : V → ℕ :=
  ∑ a : CurrentCopy n, if c a = b then term a.1 else 0

variable [DecidableEq E]

private theorem prod_currentCopy (term : E → V → ℕ) (n : E → Fin 3)
    (σ τ : V → Bool) :
    (∏ e : E, (monomial (term e) σ + monomial (term e) τ) ^ (n e).val) =
      ∑ c : CurrentCopy n → ZMod 2,
        monomial (currentDegree term c 1) σ * monomial (currentDegree term c 0) τ := by
  classical
  have sum_two (f : ZMod 2 → ℝ) : (∑ b, f b) = f 0 + f 1 := by
    exact Fin.sum_univ_two f
  have zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
    fin_cases i <;> decide
  calc
    _ = ∏ a : CurrentCopy n, (monomial (term a.1) σ + monomial (term a.1) τ) := by
      rw [Fintype.prod_sigma]
      simp
    _ = ∏ a : CurrentCopy n, ∑ b : ZMod 2,
        if b = 1 then monomial (term a.1) σ else monomial (term a.1) τ := by
      simp [sum_two, add_comm]
    _ = ∑ c : CurrentCopy n → ZMod 2, ∏ a : CurrentCopy n,
        if c a = 1 then monomial (term a.1) σ else monomial (term a.1) τ :=
      Fintype.prod_sum _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      simp only [currentDegree, monomial_sum, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro a _
      have hc : c a = 0 ∨ c a = 1 := zero_or_one (c a)
      rcases hc with hc | hc <;> simp [hc]

private theorem boltzmann_mul_eq_sum_current
    (term : E → V → ℕ) (k : E → ℝ) (σ τ : V → Bool) :
    boltzmann Finset.univ term k σ * boltzmann Finset.univ term k τ =
      ∑ a : Σ n : E → Fin 3, CurrentCopy n → ZMod 2,
        currentWeight k a.1 *
          (monomial (currentDegree term a.2 1) σ * monomial (currentDegree term a.2 0) τ) := by
  classical
  unfold boltzmann
  rw [← Real.exp_add, ← Finset.sum_add_distrib, Real.exp_sum]
  simp only [← mul_add, exp_eq_sum_current, Fintype.sum_sigma, ← Finset.mul_sum]
  rw [Fintype.prod_sum (κ := fun _ : E => Fin 3)]
  simp only [Finset.prod_mul_distrib, currentWeight, prod_currentCopy]

variable [DecidableEq V]

/-- The product of two zero-field Gibbs numerators is a finite sum over multiplicities
and colorings with the prescribed source parity in each color. -/
theorem numerator_mul_eq_sum_current (term : E → V → ℕ) (k : E → ℝ) (p q : V → ℕ) :
    numerator Finset.univ term k p * numerator Finset.univ term k q =
      (2 : ℝ) ^ (2 * Fintype.card V) * ∑ n : E → Fin 3, currentWeight k n *
        ∑ c : CurrentCopy n → ZMod 2,
          if (fun v => (currentDegree term c 1 v : ZMod 2)) = (fun v => (p v : ZMod 2)) ∧
             (fun v => (currentDegree term c 0 v : ZMod 2)) = (fun v => (q v : ZMod 2))
          then (1 : ℝ) else 0 := by
  classical
  have hprod :
      numerator Finset.univ term k p * numerator Finset.univ term k q =
        ∑ s : (V → Bool) × (V → Bool), ∑ a : Σ n : E → Fin 3, CurrentCopy n → ZMod 2,
          currentWeight k a.1 *
            (monomial (currentDegree term a.2 1 + p) s.1 *
              monomial (currentDegree term a.2 0 + q) s.2) := by
    unfold numerator
    rw [Finset.sum_mul, Fintype.sum_prod_type]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    simp only [monomial_add, mul_assoc]
    rw [show boltzmann Finset.univ term k σ *
          (monomial p σ * (boltzmann Finset.univ term k τ * monomial q τ)) =
        (boltzmann Finset.univ term k σ * boltzmann Finset.univ term k τ) *
          (monomial p σ * monomial q τ) by ring]
    rw [boltzmann_mul_eq_sum_current, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hsum (r s : V → ℕ) :
      (∑ στ : (V → Bool) × (V → Bool), monomial r στ.1 * monomial s στ.2) =
        (∑ σ : V → Bool, monomial r σ) * (∑ τ : V → Bool, monomial s τ) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [hprod, Finset.sum_comm, Fintype.sum_sigma]
  simp only [← Finset.mul_sum, hsum, sum_monomial_add_eq, funext_iff,
    ZMod.natCast_eq_natCast_iff']
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hp : ∀ v, currentDegree term c 1 v % 2 = p v % 2 <;>
    by_cases hq : ∀ v, currentDegree term c 0 v % 2 = q v % 2 <;>
    simp [hp, hq, two_mul, pow_add]

omit [Fintype E] in
/-- The doubled current expansion for a finite set of edges in an arbitrary ambient type. -/
theorem numerator_mul_eq_sum_current_on (S : Finset E) (term : E → V → ℕ)
    (k : E → ℝ) (p q : V → ℕ) :
    numerator S term k p * numerator S term k q =
      (2 : ℝ) ^ (2 * Fintype.card V) * ∑ n : S → Fin 3, currentWeight (fun e : S => k e) n *
        ∑ c : CurrentCopy n → ZMod 2,
          if (fun v => (currentDegree (fun e : S => term e) c 1 v : ZMod 2)) =
               (fun v => (p v : ZMod 2)) ∧
             (fun v => (currentDegree (fun e : S => term e) c 0 v : ZMod 2)) =
               (fun v => (q v : ZMod 2))
          then (1 : ℝ) else 0 := by
  have restrict (r : V → ℕ) : numerator S term k r =
      numerator (Finset.univ : Finset S) (fun e : S => term e) (fun e : S => k e) r := by
    simp only [numerator, boltzmann]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.sum_coe_sort S (fun e => k e * monomial (term e) σ)]
  rw [restrict p, restrict q, numerator_mul_eq_sum_current]

end FiniteSpin
end ConstructiveQFT.Model.Ising3D.ScalingLimit

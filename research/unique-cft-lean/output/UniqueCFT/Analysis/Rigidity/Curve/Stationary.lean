module

public import UniqueCFT.Analysis.Rigidity.Curve.Cell
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-! Sampling a family of monic sign conditions with one polynomial
whose specialization at the origin has no nonzero roots. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Curve

open Polynomial SignType
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type}

theorem analytic_mul_coeff {p q : E → ℝ[X]}
    (hp : ∀ n, AnalyticAt ℝ (fun y => (p y).coeff n) 0)
    (hq : ∀ n, AnalyticAt ℝ (fun y => (q y).coeff n) 0) (n : ℕ) :
    AnalyticAt ℝ (fun y => (p y * q y).coeff n) 0 := by
  simp only [coeff_mul]
  exact Finset.analyticAt_fun_sum _ fun i _ => (hp i.1).mul (hq i.2)

theorem analytic_prod_coeff (p : ι → E → ℝ[X])
    (hc : ∀ i n, AnalyticAt ℝ (fun y => (p i y).coeff n) 0)
    (s : Finset ι) (n : ℕ) :
    AnalyticAt ℝ (fun y => (∏ i ∈ s, p i y).coeff n) 0 := by
  induction s using Finset.induction_on generalizing n with
  | empty => simp only [Finset.prod_empty]; exact analyticAt_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact analytic_mul_coeff (p := p i) (q := fun y => ∏ j ∈ s, p j y) (hc i) ih n

variable [Fintype ι]

theorem stationary (p : ι → E → ℝ[X]) (k : ι → SignType)
    (hc : ∀ i n, AnalyticAt ℝ (fun y => (p i y).coeff n) 0)
    (hn : ∀ i, ∃ d : ℕ, ∀ y, (p i y).natDegree = d)
    (hm : ∀ i y, (p i y).Monic) {L : E →L[ℝ] ℝ}
    (hguard : ∃ i, k i = -1 ∧ ∀ y, p i y = X^2 - C ((L y)^2))
    (h0 : ∀ i, p i 0 = X ^ (p i 0).natDegree) :
    ∃ F : E → ℝ[X], (∀ n, AnalyticAt ℝ (fun y => (F y).coeff n) 0) ∧
      (∃ d : ℕ, ∀ y, (F y).natDegree = d) ∧ (∀ y, F y ≠ 0) ∧
      (∀ t, (F 0).eval t = 0 → t = 0) ∧
      ∀ y, (∃ t : ℝ, ∀ i, sign ((p i y).eval t) = k i) →
        ∃ t : ℝ, (F y).eval t = 0 ∧ ∀ i, sign ((p i y).eval t) = k i := by
  obtain ⟨i,hi,hg⟩ := hguard
  choose d hd using hn
  let H (y : E) := ∏ i, p i y
  let N := ∑ i, d i
  have hN : 0 < N := by
    have h : d i = 2 := by rw [← hd i 0,hg,natDegree_X_pow_sub_C]
    exact lt_of_lt_of_le (show 0 < d i by omega)
      (Finset.single_le_sum (f := d) (fun j _ => Nat.zero_le _) (Finset.mem_univ _))
  have hD (y : E) : (H y).natDegree = N := by
    unfold H
    rw [natDegree_prod_of_monic _ _ (fun i _ => hm i y)]
    exact Finset.sum_congr rfl fun i _ => hd i y
  have hh : ∀ y, H y ≠ 0 := fun y => (monic_prod_of_monic _ _ (fun i _ => hm i y)).ne_zero
  have he (y) : derivative (H y) ≠ 0 := derivative_ne_zero.mpr ((hD y).trans_ne hN.ne')
  refine ⟨fun y => H y * derivative (H y),?_,⟨N+(N-1),?_⟩,
    fun y => mul_ne_zero (hh y) (he y),?_,?_⟩
  · have ha : ∀ n, AnalyticAt ℝ (fun y => (H y).coeff n) 0 := analytic_prod_coeff p hc _
    apply analytic_mul_coeff (p := H) (q := fun y => derivative (H y)) ha
    intro n
    simp only [coeff_derivative]
    exact (ha (n+1)).mul analyticAt_const
  · intro y
    dsimp only
    rw [natDegree_mul (hh y) (he y),natDegree_derivative,hD]
  · have hz : H 0 = X^N := by
      unfold H
      rw [show N = ∑ i, d i from rfl,← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun i _ => (h0 i).trans (by rw [hd])
    intro t ht
    by_contra hne
    dsimp only at ht
    rw [hz,eval_mul,derivative_X_pow,eval_mul,eval_pow,eval_pow,eval_X,eval_C] at ht
    exact (mul_ne_zero (pow_ne_zero _ hne)
      (mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') (pow_ne_zero _ hne))) ht
  intro y ht
  exact cell_sample (fun j => p j y) k (r := L y) ⟨i,hi,hg y⟩ ht

end UniqueCFT.Rigidity.Curve
end

module

public import NonzeroQFT.CurrentExpansion
public import NonzeroQFT.CurrentPairing
public import NonzeroQFT.CurrentSwitching
public import NonzeroQFT.GriffithsBox

/-! The one-pair Wick recurrence for finite zero-field boxes. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit
namespace FiniteSpin

open scoped BigOperators

variable {V E I : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

omit [Fintype V] in
private theorem cast_single (x v : V) : ((Pi.single x (1 : ℕ) : V → ℕ) v : ZMod 2) =
    Current.vertex x v := by
  by_cases h : v = x <;> simp [Current.vertex, h]

omit [Fintype V] [DecidableEq E] in
private theorem cast_degree_eq_boundary (S : Finset E) (term : E → V → ℕ)
    (left right : S → V)
    (hterm : ∀ e : S, term e = Pi.single (left e) 1 + Pi.single (right e) 1)
    {n : S → Fin 3} (c : CurrentCopy n → ZMod 2) (b : ZMod 2) :
    (fun v => (currentDegree (fun e : S => term e) c b v : ZMod 2)) =
      Current.boundary (fun a => left a.1) (fun a => right a.1)
        (fun a : CurrentCopy n => if c a = b then 1 else 0) := by
  funext v
  simp only [currentDegree, Finset.sum_apply, Nat.cast_sum, Current.boundary]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : c a = b <;>
    simp [h, hterm a.1, Nat.cast_add, cast_single]

private theorem color_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  have h (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  exact h b

private theorem numerator_mul_eq_weighted_colorCount (S : Finset E) (term : E → V → ℕ)
    (left right : S → V)
    (hterm : ∀ e : S, term e = Pi.single (left e) 1 + Pi.single (right e) 1)
    (k : E → ℝ) (p q : V → ℕ) :
    numerator S term k p * numerator S term k q =
      (2 : ℝ) ^ (2 * Fintype.card V) * ∑ n : S → Fin 3, currentWeight (fun e : S => k e) n *
        (Current.colorCount (fun a : CurrentCopy n => left a.1) (fun a => right a.1)
          (fun v => (p v : ZMod 2)) (fun v => (q v : ZMod 2)) : ℝ) := by
  classical
  rw [numerator_mul_eq_sum_current_on]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  congr 1
  have hc1 (c : CurrentCopy n → ZMod 2) : (fun a => if c a = 1 then 1 else 0) = c := by
    funext a
    rcases color_cases (c a) with h | h <;> simp [h]
  have hc0 (c : CurrentCopy n → ZMod 2) : (fun a => if c a = 0 then 1 else 0) = 1 - c := by
    funext a
    rcases color_cases (c a) with h | h <;> simp [h]
  simp_rw [cast_degree_eq_boundary S term left right hterm, hc1, hc0]
  rw [Current.colorCount, Fintype.card_subtype]
  simp

private def sourceExponents (z : I → V) (s : Finset I) : V → ℕ :=
  ∑ i ∈ s, Pi.single (z i) 1

omit [Fintype V] in
private theorem cast_sourceExponents (z : I → V) (s : Finset I) :
    (fun v => (sourceExponents z s v : ZMod 2)) = ∑ i ∈ s, Current.vertex (z i) := by
  funext v
  simp [sourceExponents, Finset.sum_apply, Nat.cast_sum, cast_single]

private theorem monomial_single (x : V) (σ : V → Bool) :
    monomial (Pi.single x 1) σ = sign (σ x) := by
  classical
  unfold monomial
  rw [Finset.prod_eq_single x]
  · simp
  · intro y _ hy
    simp [Pi.single_eq_of_ne hy]
  · simp

private theorem monomial_sourceExponents (z : I → V) (s : Finset I) (σ : V → Bool) :
    monomial (sourceExponents z s) σ = ∏ i ∈ s, sign (σ (z i)) := by
  simp [sourceExponents, monomial_sum, monomial_single]

private theorem numerator_pair_le_sum [Fintype I] [DecidableEq I] (S : Finset E)
    (term : E → V → ℕ) (left right : S → V)
    (hterm : ∀ e : S, term e = Pi.single (left e) 1 + Pi.single (right e) 1)
    (k : E → ℝ) (hk : ∀ e ∈ S, 0 ≤ k e) (z : I → V) (a : I) :
    numerator S term k (sourceExponents z Finset.univ) * numerator S term k 0 ≤
      ∑ j ∈ Finset.univ.erase a,
        numerator S term k (sourceExponents z ((Finset.univ.erase a).erase j)) *
          numerator S term k (Pi.single (z a) 1 + Pi.single (z j) 1) := by
  simp_rw [numerator_mul_eq_weighted_colorCount S term left right hterm k]
  simp only [cast_sourceExponents, Pi.zero_apply, Nat.cast_zero, Pi.add_apply, Nat.cast_add,
    cast_single]
  rw [← Finset.mul_sum, Finset.sum_comm]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) _)
  apply Finset.sum_le_sum
  intro n _
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (currentWeight_nonneg (fun e : S => k e)
    (fun e => hk e e.property) n)
  rw [← Nat.cast_sum]
  exact_mod_cast Current.colorCount_le_sum_erase_pair (fun a : CurrentCopy n => left a.1)
    (fun a => right a.1) z a

private theorem expectation_pair_le_sum [Fintype I] [DecidableEq I] (S : Finset E)
    (term : E → V → ℕ) (left right : S → V)
    (hterm : ∀ e : S, term e = Pi.single (left e) 1 + Pi.single (right e) 1)
    (k : E → ℝ) (hk : ∀ e ∈ S, 0 ≤ k e) (z : I → V) (a : I) :
    expectation S term k (sourceExponents z Finset.univ) ≤
      ∑ j ∈ Finset.univ.erase a,
        expectation S term k (Pi.single (z a) 1 + Pi.single (z j) 1) *
          expectation S term k (sourceExponents z ((Finset.univ.erase a).erase j)) := by
  have h := numerator_pair_le_sum S term left right hterm k hk z a
  have hz := partition_pos S term k
  unfold expectation
  calc
    _ = (numerator S term k (sourceExponents z Finset.univ) * numerator S term k 0) /
        (numerator S term k 0) ^ 2 := by field_simp
    _ ≤ (∑ j ∈ Finset.univ.erase a,
        numerator S term k (sourceExponents z ((Finset.univ.erase a).erase j)) *
          numerator S term k (Pi.single (z a) 1 + Pi.single (z j) 1)) /
        (numerator S term k 0) ^ 2 := div_le_div_of_nonneg_right h (sq_nonneg _)
    _ = _ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      field_simp

end FiniteSpin

open FiniteSpin

/-- One-step Wick inequality with a specified anchor. The labels may repeat lattice sites. -/
theorem boxExpectation_le_sum_pair {I : Type*} [Fintype I] [DecidableEq I]
    {β : ℝ} (hβ : 0 ≤ β) (r : ℕ)
    (z : I → Site) (hz : ∀ i, z i ∈ box r) (a : I) :
    boxExpectation r β .free (fun σ => ∏ i, localSpin .free σ (z i)) ≤
      ∑ j ∈ Finset.univ.erase a,
        boxExpectation r β .free (fun σ => localSpin .free σ (z a) * localSpin .free σ (z j)) *
          boxExpectation r β .free (fun σ => ∏ i ∈ (Finset.univ.erase a).erase j,
            localSpin .free σ (z i)) := by
  let S := boxBonds r
  let left (e : S) : ↥(box r) := ⟨e.val.1, (mem_boxBonds.mp e.property).1⟩
  let right (e : S) : ↥(box r) := ⟨boxBondTarget e.val, (mem_boxBonds.mp e.property).2⟩
  let sites (i : I) : ↥(box r) := ⟨z i, hz i⟩
  have h := expectation_pair_le_sum S (bondExponents r) left right
    (fun e => bondExponents_eq_pair e.property) (fun _ => β) (fun _ _ => hβ) sites a
  have hprod (s : Finset I) : expectation S (bondExponents r) (fun _ => β)
      (sourceExponents sites s) =
      boxExpectation r β .free (fun σ => ∏ i ∈ s, localSpin .free σ (z i)) := by
    apply expectation_boxBonds_eq
    intro σ
    rw [monomial_sourceExponents]
    exact Finset.prod_congr rfl fun i _ => by
      simp [localSpin, hz i, sign, sites]
  have hpair (j : I) : expectation S (bondExponents r) (fun _ => β)
      (Pi.single (sites a) 1 + Pi.single (sites j) 1) =
      boxExpectation r β .free (fun σ => localSpin .free σ (z a) * localSpin .free σ (z j)) := by
    apply expectation_boxBonds_eq
    intro σ
    simp [monomial_add, monomial_single, localSpin, hz a, hz j, sites, sign]
  simpa only [hprod, hpair] using h

/-- The free-box Wick bound at every nonnegative inverse temperature. -/
theorem hasFreeBoxWickBound {β : ℝ} (hβ : 0 ≤ β) : HasFreeBoxWickBound β := by
  apply HasFreeBoxSpinPairStep.hasFreeBoxWickBound _ hβ
  intro r k z hz
  have h := boxExpectation_le_sum_pair hβ r z hz (0, 0)
  rw [Finset.sum_subtype _ (p := fun j => j ≠ ((0, 0) : Fin (k + 1) × Fin 2))
    (by simp)] at h
  exact h

end ConstructiveQFT.Model.Ising3D.ScalingLimit

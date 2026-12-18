module

public import StressTensor.Ward.Wick

/-! One choice of Wick product with deterministic recursion, valid for
every signal. The same choice can be used after cutting a magnetic leg
near a cell or after replacing one coordinate of the report. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq ι]

/-- Subtract the instrumental contraction of one label with every other.
The peeling order depends only on the finite label set. -/
def polynomial (q : ι → E) (J : Finset ι) (y : E) : ℝ :=
  if h : J.Nonempty then
    let i := h.choose
    let S := J.erase i
    ⟪q i, y⟫ * polynomial q S y -
      ∑ j ∈ S, ⟪q j, q i⟫ * polynomial q (S.erase j) y
  else 1
termination_by J.card
decreasing_by
  · exact Finset.card_lt_card (Finset.erase_ssubset h.choose_spec)
  · exact lt_of_le_of_lt (Finset.card_le_card (Finset.erase_subset _ _))
      (Finset.card_lt_card (Finset.erase_ssubset h.choose_spec))

theorem polynomial_empty (q : ι → E) (y : E) : polynomial q ∅ y = 1 := by
  rw [polynomial, dite_eq_right Finset.not_nonempty_empty]

theorem polynomial_step (q : ι → E) {J : Finset ι} (h : J.Nonempty) :
    polynomial q J =
      fun y => ⟪q h.choose, y⟫ * polynomial q (J.erase h.choose) y -
        ∑ j ∈ J.erase h.choose, ⟪q j, q h.choose⟫ *
          polynomial q ((J.erase h.choose).erase j) y := by
  funext y
  rw [polynomial, dite_eq_left h]

theorem polynomial_wick [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (q : ι → E) (J : Finset ι) : Wick q J (polynomial q J) := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with h | h
    · subst J
      rw [show polynomial q ∅ = _ from funext (polynomial_empty q)]
      exact Wick.empty q
    rw [polynomial_step q h]
    have hs := Finset.erase_ssubset h.choose_spec
    have hh := Wick.insert (Finset.notMem_erase h.choose J) (ih _ hs)
      (G := fun j => polynomial q ((J.erase h.choose).erase j))
      (fun j => ih _ (Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset _ _) hs))
    rwa [Finset.insert_erase h.choose_spec] at hh

/-- Each factor records precisely its own linear readout and Gaussian
standard deviation. This retains small factors for near-contact legs. -/
def factor (x y : E) : ℝ := |⟪x, y⟫| + ‖x‖

theorem factor_nonneg (x y : E) : 0 ≤ factor x y :=
  add_nonneg (abs_nonneg _) (norm_nonneg _)

theorem linear_le_factor (x y : E) : |⟪x, y⟫| ≤ factor x y :=
  le_add_of_nonneg_right (norm_nonneg _)

theorem norm_le_factor (x y : E) : ‖x‖ ≤ factor x y :=
  le_add_of_nonneg_left (abs_nonneg _)

theorem pair_le_factors (x u y : E) : |⟪x, u⟫| ≤ factor x y * factor u y :=
  (abs_real_inner_le_norm x u).trans
    (mul_le_mul (norm_le_factor x y) (norm_le_factor u y) (norm_nonneg _) (factor_nonneg _ _))

private theorem insert_bound (q : ι → E) (S : Finset ι) (i : ι) (y : E)
    (h : |polynomial q S y| ≤ (S.card.factorial : ℝ) * ∏ k ∈ S, factor (q k) y)
    (hg : ∀ j ∈ S, |polynomial q (S.erase j) y| ≤
      ((S.erase j).card.factorial : ℝ) * ∏ k ∈ S.erase j, factor (q k) y) :
    |⟪q i, y⟫ * polynomial q S y -
      ∑ j ∈ S, ⟪q j, q i⟫ * polynomial q (S.erase j) y| ≤
      ((S.card + 1).factorial : ℝ) * (factor (q i) y * ∏ k ∈ S, factor (q k) y) := by
  let B := (S.card.factorial : ℝ) * (factor (q i) y * ∏ k ∈ S, factor (q k) y)
  have hp : |⟪q i, y⟫ * polynomial q S y| ≤ B := by
    rw [abs_mul]
    refine (mul_le_mul (linear_le_factor (q i) y) h (abs_nonneg _) (factor_nonneg _ _)).trans_eq ?_
    exact mul_left_comm _ _ _
  have hj (j : ι) (hj : j ∈ S) : |⟪q j, q i⟫ * polynomial q (S.erase j) y| ≤ B := by
    have hc : ((S.erase j).card.factorial : ℝ) ≤ S.card.factorial := by
      exact_mod_cast Nat.factorial_le (Finset.card_le_card (Finset.erase_subset j S))
    have hle := (hg j hj).trans (mul_le_mul_of_nonneg_right hc
      (Finset.prod_nonneg fun _ _ => factor_nonneg _ _))
    rw [abs_mul]
    refine (mul_le_mul (pair_le_factors (q j) (q i) y) hle (abs_nonneg _)
      (mul_nonneg (factor_nonneg _ _) (factor_nonneg _ _))).trans_eq ?_
    unfold B
    rw [← Finset.mul_prod_erase S (fun k => factor (q k) y) hj]
    ring
  refine (abs_sub _ _).trans ((add_le_add hp
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hj))).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  unfold B
  ring

theorem polynomial_bound (q : ι → E) (J : Finset ι) (y : E) :
    |polynomial q J y| ≤ (J.card.factorial : ℝ) * ∏ k ∈ J, factor (q k) y := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with h | h
    · subst J
      simp [polynomial_empty]
    have hs := Finset.erase_ssubset h.choose_spec
    have hb := insert_bound q (J.erase h.choose) h.choose y (ih _ hs)
      (fun j _ => ih _ (Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset _ _) hs))
    rw [Finset.card_erase_add_one h.choose_spec, Finset.mul_prod_erase J (fun k => factor (q k) y) h.choose_spec] at hb
    rw [polynomial_step q h]
    exact hb

end StressTensor.Ward
end

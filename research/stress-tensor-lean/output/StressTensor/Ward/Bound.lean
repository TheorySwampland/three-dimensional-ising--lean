module

public import StressTensor.Ward.Factor

/-! The Wick readout in the true report law retains the product of all
leg scales, not just a common bound. In particular one or two small
windows gain their full powers even if they overlap other windows. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {m : ℕ}

private theorem product_power (n : ℕ) (g : Fin m → ℝ) (hg : ∀ i, 0 ≤ g i) :
    (∏ i, g i)^n ≤ 1 + ∑ i, (g i)^(n * (m+1)) := by
  have hs : 0 ≤ ∑ i, (g i)^(n * (m+1)) :=
    Finset.sum_nonneg fun i _ => pow_nonneg (hg i) _
  rcases Finset.univ.eq_empty_or_nonempty (α := Fin m) with h | h
  · rw [h, Finset.prod_empty, one_pow, Finset.sum_empty, add_zero]
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image g h
  have hp := Finset.prod_le_prod₀ (s := Finset.univ) (fun j _ => hg j)
    (fun j hj => (hi j hj).trans (le_max_right (1:ℝ) (g i)))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
  refine (pow_le_pow_left₀ (Finset.prod_nonneg fun j _ => hg j) hp n).trans ?_
  rw [← pow_mul, Nat.mul_comm]
  refine (pow_le_pow_right₀ (le_max_left ..)
    (Nat.mul_le_mul_left n (Nat.le_succ m))).trans ?_
  rw [max_pow_of_nonneg zero_le_one (hg i), one_pow]
  exact max_le (le_add_of_nonneg_right hs)
    ((Finset.single_le_sum (f := fun j => (g j)^(n*(m+1)))
      (fun j _ => pow_nonneg (hg j) _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem normalized_power (n : ℕ) (q : Fin m → E) (u : Fin m → ℝ) (hu : ∀ i, 0 < u i) (y : E) :
    |polynomial q Finset.univ y| ^ n ≤
      ((m.factorial : ℝ) * ∏ i, u i)^n *
        (1 + ∑ i, (factor (q i) y / u i)^(n * (m+1))) := by
  have he : (∏ i, factor (q i) y) =
      (∏ i, u i) * ∏ i, (factor (q i) y / u i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ (hu i).ne').symm
  have hp := polynomial_bound q Finset.univ y
  rw [Finset.card_univ, Fintype.card_fin, he, ← mul_assoc] at hp
  refine (pow_le_pow_left₀ (abs_nonneg _) hp n).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left
    (product_power n _ fun i => div_nonneg (factor_nonneg _ _) (hu i).le) (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => (hu i).le)) _)

def powerCost (m n : ℕ) : ℝ := (m.factorial : ℝ) ^ n * (1 + m * factorScale (n * (m+1)))

def readoutCost (m : ℕ) : ℝ := powerCost m 2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem normalized_polynomial (q : Fin m → E) (u : Fin m → ℝ) (hu : ∀ i, 0 < u i) (y : E) :
    polynomial q Finset.univ y ^ 2 ≤
      ((m.factorial : ℝ) * ∏ i, u i)^2 *
        (1 + ∑ i, (factor (q i) y / u i)^(2 * (m+1))) := by
  simpa only [sq_abs] using normalized_power 2 q u hu y

theorem readoutCost_nonneg (m : ℕ) : 0 ≤ readoutCost m :=
  mul_nonneg (sq_nonneg _) (add_nonneg zero_le_one
    (mul_nonneg (Nat.cast_nonneg _) (factorScale_nonneg _)))

variable [Fintype Ω] (p : Ω → ℝ) (S : Ω → E) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
include hp h1

theorem readout_power (d : ℕ) (hd : 0 < d) (q : Fin m → E) (u : Fin m → ℝ) (hu : ∀ i, 0 < u i)
    (hn : ∀ i, ‖q i‖ ≤ u i)
    (hs : ∀ i, (∑ ω, p ω * |⟪q i, S ω⟫| ^ (d * (m+1))) ≤ (u i) ^ (d * (m+1))) :
    (∫ y, |polynomial q Finset.univ y| ^ d ∂Local.reportLaw p S) ≤
      powerCost m d * (∏ i, u i)^d := by
  let n := d * (m+1)
  let ρ := Local.reportLaw p S
  have hr : IsProbabilityMeasure ρ := Local.probability_report p S hp h1
  let H (i : Fin m) (y : E) := (factor (q i) y / u i) ^ n
  have hi (i : Fin m) : Integrable (H i) ρ := by
    simp only [H, div_pow]
    exact (factor_report_integrable p S hp h1 (q i) n).div_const _
  have hle (i : Fin m) : (∫ y, H i y ∂ρ) ≤ factorScale n := by
    have hn' : 0 < n := Nat.mul_pos hd (Nat.succ_pos _)
    simp only [H, div_pow, integral_div]
    exact (div_le_iff₀ (pow_pos (hu i) n)).mpr (factor_report p S hp h1 _ hn' (hn i) (hs i))
  have hsum := integrable_finsetSum Finset.univ fun i _ => hi i
  refine (integral_mono_of_nonneg (.of_forall fun _ => pow_nonneg (abs_nonneg _) _)
    (((integrable_const (1 : ℝ)).add hsum).const_mul (((m.factorial : ℝ) * ∏ i, u i)^d))
    (.of_forall fun y => normalized_power d q u hu y)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (integrable_const _) hsum, integral_const, probReal_univ,
    one_smul, integral_finsetSum _ (fun i _ => hi i)]
  have htot := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hle i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
  refine (mul_le_mul_of_nonneg_left (add_le_add_right htot 1) (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => (hu i).le)) _)).trans_eq ?_
  unfold powerCost n
  ring

theorem readout_bound (q : Fin m → E) (u : Fin m → ℝ) (hu : ∀ i, 0 < u i)
    (hn : ∀ i, ‖q i‖ ≤ u i)
    (hs : ∀ i, (∑ ω, p ω * |⟪q i, S ω⟫| ^ (2 * (m+1))) ≤ (u i) ^ (2 * (m+1))) :
    (∫ y, polynomial q Finset.univ y ^ 2 ∂Local.reportLaw p S) ≤
      readoutCost m * (∏ i, u i)^2 := by
  simpa only [sq_abs, readoutCost] using readout_power p S hp h1 2 (by decide) q u hu hn hs

end StressTensor.Ward
end

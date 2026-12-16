module

public import UniqueCFT.Entropy.Kosaki.Bound
public import UniqueCFT.Entropy.Kosaki.Scalar
import UniqueCFT.Entropy.SSA.Interpolation

/-! Finite relative entropy as a spectral sum. The support hypothesis
is needed only at positive overlap weights. In particular domination
is sufficient and no perturbation of a singular density is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Matrix SSA MeasureTheory Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ χ : Matrix ι ι ℝ}

private def atom (D : Resolution ρ) (E : Resolution χ) (i j : ι) (t : ℝ) :=
  D.weight E i j * (1 / (E.val i / D.val j + t) - 1 / (1 + t))

private theorem positive_domain (D : Resolution ρ) (E : Resolution χ) {i j : ι}
    (hw : D.weight E i j ≠ 0) : 0 < D.val j :=
  (D.nonneg j).lt_of_ne fun h => hw (by rw [Resolution.weight, ← h, zero_mul])

private theorem integrable_atom (D : Resolution ρ) (E : Resolution χ)
    (hs : ∀ i j, D.weight E i j ≠ 0 → 0 < E.val i) (i j : ι) :
    IntegrableOn (atom D E i j) (Ioi 0) := by
  by_cases hw : D.weight E i j = 0
  · unfold atom
    simp only [hw, zero_mul]
    exact integrableOn_zero
  exact (integrableOn_sub (div_pos (hs i j hw) (positive_domain D E hw))).const_mul _

private theorem integral_atom (D : Resolution ρ) (E : Resolution χ)
    (hs : ∀ i j, D.weight E i j ≠ 0 → 0 < E.val i) (i j : ι) :
    (∫ t in Ioi (0 : ℝ), atom D E i j t) =
      D.weight E i j * (Real.log (D.val j) - Real.log (E.val i)) := by
  by_cases hw : D.weight E i j = 0
  · simp [atom, hw]
  have hp := positive_domain D E hw
  have hq := hs i j hw
  unfold atom
  rw [integral_const_mul, integral_sub (div_pos hq hp), Real.log_div hq.ne' hp.ne', neg_sub]

private theorem sub_eq_atoms (D : Resolution ρ) (E : Resolution χ) (hr : ρ.trace = 1) :
    EqOn (fun t => value ρ χ t - 1 / (1 + t))
      (fun t => ∑ i, ∑ j, atom D E i j t) (Ioi 0) := by
  intro t ht
  have h (i j : ι) : D.weight E i j * (1 / (E.val i / D.val j + t)) =
      D.weight E i j * D.val j / (E.val i + t * D.val j) := by
    rcases (D.nonneg j).eq_or_lt with hz | hp
    · simp [Resolution.weight, ← hz]
    have he : E.val i / D.val j + t = (E.val i + t * D.val j) / D.val j := by
      rw [add_div, mul_div_cancel_right₀ _ hp.ne']
    rw [he, div_div_eq_mul_div, one_mul, ← mul_div_assoc]
  simp only [atom, mul_sub, h, Finset.sum_sub_distrib, ← Finset.sum_mul,
    D.sum_weight E, hr, one_mul, value_eq_sum D E ht]

theorem integrableOn (D : Resolution ρ) (E : Resolution χ)
    (hr : ρ.trace = 1) (hs : ∀ i j, D.weight E i j ≠ 0 → 0 < E.val i) :
    IntegrableOn (fun t => value ρ χ t - 1 / (1 + t)) (Ioi 0) := by
  rw [integrableOn_congr_fun (sub_eq_atoms D E hr) measurableSet_Ioi]
  exact integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => integrable_atom D E hs i j

/-- The integral equals the expected log likelihood ratio in the mixed
spectral bases. It does not depend on a choice of basis on either kernel. -/
theorem relativeEntropy_eq (D : Resolution ρ) (E : Resolution χ) (hr : ρ.trace = 1)
    (hs : ∀ i j, D.weight E i j ≠ 0 → 0 < E.val i) :
    relativeEntropy ρ χ = ∑ i, ∑ j,
      D.weight E i j * (Real.log (D.val j) - Real.log (E.val i)) := by
  unfold relativeEntropy
  rw [setIntegral_congr_fun measurableSet_Ioi (sub_eq_atoms D E hr),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => integrable_atom D E hs i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => integrable_atom D E hs i j)]
  exact Finset.sum_congr rfl fun j _ => integral_atom D E hs i j

end UniqueCFT.Entropy.Kosaki
end

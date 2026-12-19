module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43SpectralFactorization

/-! Factor the Fourier–Laplace exponential at a spectral momentum.
The common complex translation cancels by total momentum conservation. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open OSReconstruction
open scoped ComplexConjugate

variable {n m : ℕ}

/-- Reverse and conjugate the left word, append the right word, and
translate every point by the same complex vector. -/
def splice (z : Fin n → Fin (2 + 1) → ℂ) (w : Fin m → Fin (2 + 1) → ℂ)
    (c : Fin (2 + 1) → ℂ) : Fin (n + m) → Fin (2 + 1) → ℂ :=
  fun i j => Fin.append (fun k l => conj (z (Fin.rev k) l)) w i j + c j

private theorem flat_pair (z : Fin n → Fin (2 + 1) → ℂ) (p : Fin (n * (2 + 1)) → ℝ) :
    (∑ i, flattenCLEquiv n (2 + 1) z i * (p i : ℂ)) =
      ∑ i, ∑ j, z i j * (p (finProdFinEquiv (i, j)) : ℂ) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [flattenCLEquiv_apply, Equiv.symm_apply_apply]

private theorem shift_zero (c : Fin (2 + 1) → ℂ) {p : Fin (n * (2 + 1)) → ℝ}
    (hp : p ∈ section43WightmanSpectralRegion 2 n) :
    (∑ i : Fin n, ∑ j : Fin (2 + 1), c j * (p (finProdFinEquiv (i, j)) : ℂ)) = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h : (∑ i : Fin n, p (finProdFinEquiv (i, j))) = 0 :=
    congrFun (show section43TotalMomentumFlat 2 n p = 0 from hp.2) j
  rw [← Finset.mul_sum, ← Complex.ofReal_sum, h, Complex.ofReal_zero, mul_zero]

private theorem pair_splice (z : Fin n → Fin (2 + 1) → ℂ) (w : Fin m → Fin (2 + 1) → ℂ)
    (c : Fin (2 + 1) → ℂ) {p : Fin ((n + m) * (2 + 1)) → ℝ}
    (hp : p ∈ section43WightmanSpectralRegion 2 (n + m)) :
    (∑ i, flattenCLEquiv (n + m) (2 + 1) (splice z w c) i * (p i : ℂ)) =
      -conj (∑ i, flattenCLEquiv n (2 + 1) z i *
        (section43NegRevFlat 2 n (section43SplitLeftFlat 2 n m p) i : ℂ)) +
      ∑ i, flattenCLEquiv m (2 + 1) w i * (section43SplitRightFlat 2 n m p i : ℂ) := by
  simp only [flat_pair, splice, add_mul, Finset.sum_add_distrib]
  rw [shift_zero c hp, add_zero, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, section43SplitRightFlat_apply]
  congr 1
  rw [← Equiv.sum_comp (Fin.revPerm (n := n))]
  simp only [Fin.revPerm_apply, Fin.rev_rev, section43NegRevFlat, Equiv.symm_apply_apply,
    section43SplitLeftFlat_apply, Complex.ofReal_neg, mul_neg, Finset.sum_neg_distrib,
    map_neg, neg_neg, map_sum, map_mul, Complex.conj_ofReal]

/-- At a spectral momentum the exponential of the spliced configuration factors
as the conjugate left exponential times the right exponential. -/
theorem phase_splice (z : Fin n → Fin (2 + 1) → ℂ) (w : Fin m → Fin (2 + 1) → ℂ)
    (c : Fin (2 + 1) → ℂ) {p : Fin ((n + m) * (2 + 1)) → ℝ}
    (hp : p ∈ section43WightmanSpectralRegion 2 (n + m)) :
    Complex.exp (Complex.I * ∑ i, flattenCLEquiv (n + m) (2 + 1) (splice z w c) i *
      (p i : ℂ)) =
    conj (Complex.exp (Complex.I * ∑ i, flattenCLEquiv n (2 + 1) z i *
      (section43NegRevFlat 2 n (section43SplitLeftFlat 2 n m p) i : ℂ))) *
    Complex.exp (Complex.I * ∑ i, flattenCLEquiv m (2 + 1) w i *
      (section43SplitRightFlat 2 n m p i : ℂ)) := by
  rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I,
    pair_splice z w c hp, mul_add, mul_neg, neg_mul]

#check @splice
#check @phase_splice
#print axioms splice
#print axioms phase_splice

end StressTensor.IsingIII.OPE.Buffered.Tube
end

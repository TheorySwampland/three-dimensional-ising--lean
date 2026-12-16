module

public import Bochner.FejerPD
import Mathlib.MeasureTheory.Group.Integral

/-! Positivity of the integral of a translation kernel on Euclidean space.
Real quadratic tests see only the symmetric part. Symmetrizing first allows
application of the complex Fourier positivity theorem at zero frequency. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory Complex

/-- Positivity tested by real vectors suffices for positivity of the
integral. The kernel need not be even. -/
theorem integral_nonneg_of_real_kernel
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {D : V → ℝ}
    (h : ∀ (n : ℕ) (z : Fin n → V) (a : Fin n → ℝ),
      0 ≤ ∑ i, ∑ j, a i * a j * D (z i - z j))
    (hc : Continuous D) (hi : Integrable D volume) : 0 ≤ ∫ z, D z := by
  let S := fun z => D z + D (-z)
  have hs (n : ℕ) (z : Fin n → V) (a : Fin n → ℝ) :
      0 ≤ ∑ i, ∑ j, a i * a j * S (z i - z j) := by
    simp only [S, mul_add, Finset.sum_add_distrib]
    refine add_nonneg (h n z a) ?_
    simpa only [neg_sub_neg, neg_sub] using h n (fun i => -z i) a
  have hp : IsPositiveDefinite (fun z => (S z : ℂ)) := by
    constructor
    · intro z
      simp only [S, neg_neg, Complex.conj_ofReal, add_comm]
    · intro n z a
      simp only [Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, neg_mul, sub_neg_eq_add,
        add_mul, Finset.sum_add_distrib]
      exact add_nonneg (hs n z (fun i => (a i).re)) (hs n z (fun i => (a i).im))
  have hsc : Continuous S := hc.add (hc.comp continuous_neg)
  have hsi : Integrable S volume := hi.add hi.comp_neg
  have hF := pd_l1_fourier_re_nonneg_theorem _ hp hsi.ofReal
    (Complex.continuous_ofReal.comp hsc) 0
  rw [Real.fourier_eq] at hF
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul,
    integral_complex_ofReal, Complex.ofReal_re] at hF
  unfold S at hF
  rw [integral_add hi hi.comp_neg, integral_neg_eq_self] at hF
  linarith

end UniqueCFT
end

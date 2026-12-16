module

public import UniqueCFT.Entropy.Cocycle.Multiplier
import Mathlib.Tactic.Ring

/-! Finite spectral resolutions in logarithmic coordinates.
No orthogonality between the two different families is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Cocycle

open MeasureTheory FourierTransform Filter PulseWord.Algebra.Spectrum

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (a : ι → ℝ) (v : ι → H)

/-- The centered vector resolvent. -/
def vector (u : ℝ) : H := ∑ i, test (a i) u • v i

/-- The centered scalar resolvent. -/
def scalar (u : ℝ) : ℝ := ∑ i, shift (a i) u * ‖v i‖ ^ 2

theorem continuous_vector : Continuous (vector a v) :=
  continuous_finsetSum _ fun i _ => (test_contDiff (a i)).continuous.smul continuous_const

theorem vector_integrable : Integrable (vector a v) :=
  integrable_finsetSum _ fun i _ => (test_integrable (a i)).smul_const (v i)

omit [InnerProductSpace ℂ H] in
theorem scalar_integrable : Integrable (scalar a v) :=
  integrable_finsetSum _ fun i _ => (shift_integrable (a i)).mul_const _

omit [InnerProductSpace ℂ H] in
theorem integral_scalar : (∫ u, scalar a v u) = -(∑ i, a i * ‖v i‖ ^ 2) := by
  unfold scalar
  rw [integral_finsetSum _ (fun i _ => (shift_integrable (a i)).mul_const _)]
  simp only [integral_mul_const, integral_shift, neg_mul, Finset.sum_neg_distrib]

theorem vector_eq (u : ℝ) :
    vector a v u = (∑ i, (Real.exp u / (Real.exp u + Real.exp (a i))) • v i) -
      Real.sigmoid u • ∑ i, v i := by
  simp only [vector, test, shift, sigmoid_sub, Complex.coe_smul, sub_smul,
    Finset.sum_sub_distrib, Finset.smul_sum]

omit [InnerProductSpace ℂ H] in
theorem scalar_eq (u : ℝ) :
    scalar a v u = (∑ i, Real.exp u / (Real.exp u + Real.exp (a i)) * ‖v i‖ ^ 2) -
      Real.sigmoid u * ∑ i, ‖v i‖ ^ 2 := by
  simp only [scalar, shift, sigmoid_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]

variable [CompleteSpace H]

theorem transform_vector (t : ℝ) :
    𝓕 (vector a v) t = ∑ i, 𝓕 (test (a i)) t • v i := by
  rw [Real.fourier_eq]
  simp only [vector, Finset.smul_sum, ← smul_assoc]
  rw [integral_finsetSum _ (fun i _ =>
    ((Real.fourierIntegral_convergent_iff t).mpr (test_integrable (a i))).smul_const (v i))]
  exact Finset.sum_congr rfl fun i _ => integral_smul_const _ _

theorem transform_vector_integrable : Integrable (𝓕 (vector a v)) := by
  rw [funext (transform_vector a v)]
  exact integrable_finsetSum _ fun i _ => (fourier_test_integrable (a i)).smul_const (v i)

theorem transform_vector_factor {t : ℝ} (ht : t ≠ 0) :
    𝓕 (vector a v) t =
      multiplier t • ((∑ i, wave (rate * t) (Real.exp (a i)) • v i) - ∑ i, v i) := by
  rw [transform_vector]
  simp only [fourier_test _ ht, mul_smul, sub_smul, one_smul,
    ← Finset.smul_sum, Finset.sum_sub_distrib]

end UniqueCFT.Entropy.Cocycle
end

module

public import UniqueCFT.Entropy.Phase.Resolution
public import UniqueCFT.Entropy.WordFinite
import Mathlib.Tactic.Ring

/-!
# The spectral vector of the finite product reference

The common second factor contributes a unitary phase on the left.
It drops out when comparing two nested first factors.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Spectrum

theorem wave_log (s x y z : ℝ) :
    wave s (Real.exp (Real.log x + Real.log y - Real.log z)) =
      wave s x * wave s y * wave (-s) z := by
  unfold wave
  rw [Real.log_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

variable {H ι κ τ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B : VonNeumannAlgebra H} [Fintype ι] [Fintype κ] [Fintype τ]
    (R : Spectrum A ι) (S : Spectrum B κ) (T : Spectrum (join A B) τ)
    (Ω : H) (ha : Factor A) (hab : Apart A B)

def marginalLog (z : ι × κ) : ℝ :=
  Real.log (R.weights Ω z.1) + Real.log (S.weights Ω z.2)

theorem marginal_exp (z : ι × κ) (h : 0 < (R.product S ha hab).weights Ω z) :
    Real.exp (R.marginalLog S Ω z) = R.independent S Ω z := by
  have hp : R.weights Ω z.1 * S.weights Ω z.2 ≠ 0 :=
    (R.product_positive S ha hab z h).ne'
  have hr : 0 < R.weights Ω z.1 :=
    lt_of_le_of_ne ((R.ray z.1).weight_nonneg Ω) (left_ne_zero_of_mul hp).symm
  have hs : 0 < S.weights Ω z.2 :=
    lt_of_le_of_ne ((S.ray z.2).weight_nonneg Ω) (right_ne_zero_of_mul hp).symm
  rw [marginalLog, Real.exp_add, Real.exp_log hr, Real.exp_log hs]
  rfl

theorem marginal_sum :
    (∑ z, (R.product S ha hab).weights Ω z * R.marginalLog S Ω z) =
      -R.entropy Ω - S.entropy Ω := by
  rw [← R.product_cross S ha hab Ω]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : (R.product S ha hab).weights Ω z = 0
  · simp [h]
  · have hp := lt_of_le_of_ne (((R.product S ha hab).ray z).weight_nonneg Ω) (Ne.symm h)
    rw [← R.marginal_exp S Ω ha hab z hp, Real.log_exp]

theorem phase_product (s : ℝ) :
    R.phase Ω s * S.phase Ω s =
      ∑ z, (wave s (R.weights Ω z.1) * wave s (S.weights Ω z.2)) •
        ((R.product S ha hab).ray z).p := by
  rw [Fintype.sum_prod_type, phase, phase, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, mul_smul]
  rfl

theorem phase_vector (s : ℝ) :
    (∑ z, wave s (Real.exp (T.logDiff Ω (R.marginalLog S Ω) z)) •
      T.vector (R.product S ha hab) Ω z) =
        S.phase Ω s ((R.phase Ω s * T.phase Ω (-s)) Ω) := by
  have hx : R.phase Ω s * S.phase Ω s = S.phase Ω s * R.phase Ω s :=
    VonNeumannAlgebra.mem_commutant_iff.mp (hab.symm (S.phase_mem Ω s)) _ (R.phase_mem Ω s)
  rw [← mul_apply_eq_comp, ← mul_assoc, ← hx, R.phase_product S Ω ha hab s]
  conv_rhs => rw [phase, Finset.mul_sum]
  rw [Fintype.sum_prod_type, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, sum_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [logDiff, marginalLog, wave_log, vector, smul_mul_assoc, mul_smul_comm,
    smul_apply, smul_apply, mul_apply_eq_comp, mul_smul]

end UniqueCFT.Entropy.PulseWord.Algebra.Spectrum
end

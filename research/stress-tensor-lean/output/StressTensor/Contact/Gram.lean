module

public import QFTModel.Ising3D.Definition
public import UniqueCFT.Lattice.Mirror.Limit
public import UniqueCFT.Lattice.Mirror.Translate
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.Ring

/-! For a finite family of observables, pairing their Gram matrix with a
rank-one test bounds the squared norm of the vector of correlations. This
keeps the cancellation of the stress when magnetic points coalesce with
one another. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open MeasureTheory UniqueCFT.Mixing
open QFTModel.Ising3D

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem cauchy_abs {F G : Ω → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    (∫ σ, |F σ * G σ| ∂μ) ≤
      Real.sqrt (∫ σ, F σ ^ 2 ∂μ) * Real.sqrt (∫ σ, G σ ^ 2 ∂μ) := by
  have hf : MemLp F (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hF
  have hg : MemLp G (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hG
  simpa only [abs_mul, Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.rpow_two, sq_abs] using
    integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf hg

theorem cauchy_sq {F G : Ω → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    (∫ σ, F σ * G σ ∂μ)^2 ≤ (∫ σ, F σ ^ 2 ∂μ) * (∫ σ, G σ ^ 2 ∂μ) := by
  have he := pow_le_pow_left₀ (abs_nonneg _) (abs_integral_le_integral_abs.trans
    (cauchy_abs hF hG)) 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at he

variable {ι : Type*} {U V : Finset Site}

private theorem finite_cauchy (s : Finset ι) (d : ι → ℝ) (Q : ι → ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, d i * d j * Q i j) ≤
      (∑ i ∈ s, d i ^ 2) * Real.sqrt (∑ i ∈ s, ∑ j ∈ s, Q i j ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (s ×ˢ s)
    (fun p => d p.1 * d p.2) (fun p => Q p.1 p.2)
  simp only [Finset.sum_product, mul_pow] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), sq (∑ i ∈ s, d i ^ 2), Finset.sum_mul_sum]
  exact h

/-- The right hand side only needs the stress norm and an ordinary
magnetic moment at twice the arity. -/
theorem gram_sum (ν : CriticalState) (s : Finset ι)
    {F : SpinConfiguration → ℝ} (hF : SpinLocal U F)
    {G : ι → SpinConfiguration → ℝ} (hG : ∀ i ∈ s, SpinLocal V (G i)) :
    (∑ i ∈ s, (∫ σ, F σ * G i σ ∂ν.val.toMeasure)^2) ≤
      (∫ σ, F σ ^ 2 ∂ν.val.toMeasure) *
        Real.sqrt (∑ i ∈ s, ∑ j ∈ s, (∫ σ, G i σ * G j σ ∂ν.val.toMeasure)^2) := by
  let d (i : ι) := ∫ σ, F σ * G i σ ∂ν.val.toMeasure
  let W (σ : SpinConfiguration) := ∑ i ∈ s, d i * G i σ
  let Q (i j : ι) := ∫ σ, G i σ * G j σ ∂ν.val.toMeasure
  have hW : SpinLocal V W := fun σ τ h => Finset.sum_congr rfl fun i hi =>
    congrArg (d i * ·) (hG i hi σ τ h)
  have hfw : (∫ σ, F σ * W σ ∂ν.val.toMeasure) = ∑ i ∈ s, d i ^ 2 := by
    simp only [W, Finset.mul_sum, mul_left_comm (F _) (d _)]
    rw [integral_finsetSum _ (fun i hi => ((hF.product (hG i hi)).integrable ν.val).const_mul _)]
    simp only [integral_const_mul, sq, d]
  have hww : (∫ σ, W σ ^ 2 ∂ν.val.toMeasure) =
      ∑ i ∈ s, ∑ j ∈ s, d i * d j * Q i j := by
    simp only [W, sq, Finset.sum_mul_sum, mul_mul_mul_comm (d _) _ (d _)]
    have hi (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :=
      (((hG i hi).mul (hG j hj)).integrable ν.val).const_mul (d i * d j)
    rw [integral_finsetSum s (fun i hi' => integrable_finsetSum s (hi i hi'))]
    refine Finset.sum_congr rfl fun i hi' => ?_
    rw [integral_finsetSum s (hi i hi')]
    simp only [integral_const_mul, Q]
  have he := cauchy_sq (hF.memLp_two ν.val) (hW.memLp_two ν.val)
  rw [hfw, hww] at he
  have hp := he.trans (mul_le_mul_of_nonneg_left (finite_cauchy s d Q)
    (integral_nonneg fun _ => sq_nonneg _))
  rw [sq, mul_left_comm] at hp
  change (∑ i ∈ s, d i ^ 2) ≤ _
  rcases (show 0 ≤ ∑ i ∈ s, d i ^ 2 from Finset.sum_nonneg fun _ _ => sq_nonneg _).eq_or_lt
    with hz | hz
  · rw [← hz]
    exact mul_nonneg (integral_nonneg fun _ => sq_nonneg _) (Real.sqrt_nonneg _)
  exact le_of_mul_le_mul_left hp hz

end StressTensor.Contact
end

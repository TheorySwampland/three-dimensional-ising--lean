module

public import StressTensor.Measurement.Pair.Basic
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Normalization
import StressTensor.Sampling
import Mathlib.Algebra.Order.Round

/-! Reading the stress two-point coefficient in the direction orthogonal
to both bonds. The full mesh limit restricts to reciprocal integers, where
the chosen moving site is exactly the lattice site in the measurement. -/

@[expose] public section
noncomputable section
namespace StressTensor.Measurement

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {C : ℝ} {K : MixedKernel}

private def axis : Point 2 := Pi.single 2 1

private theorem axis_ne : axis ≠ 0 := by
  intro h
  have e := congrFun h 2
  simp [axis] at e

private theorem radius_axis : radius axis = 1 := by
  norm_num [radius, axis, Fin.sum_univ_three, Pi.single_apply]

private theorem shear_inversion : transform (inversionMatrix axis) shear = shear := by
  unfold transform inversionMatrix
  rw [radius_axis]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [axis, Pi.single_apply, shear, Matrix.single_apply, Matrix.mul_apply,
      Matrix.one_apply, Matrix.vecMulVec_apply, Fin.sum_univ_three]

private theorem round_axis (n : ℕ) :
    roundSite (n : ℝ)⁻¹ axis = Pi.single 2 (n : ℤ) := by
  funext d
  by_cases hd : d = 2 <;> simp [roundSite, axis, hd, div_inv_eq_mul]

/-- The two factors of −1 cancel already at finite spacing. The spin
field multiplier does not enter a moment with zero magnetic slots. -/
theorem shear_at_spacing (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (n : ℕ) :
    latticeMoment ν z ℓ (n : ℝ)⁻¹ ![0, Pi.single 2 (n : ℤ)] Fin.elim0 ![shear, shear] =
      (n : ℝ) ^ 6 * shearCorrelation ν n / ℓ.1 ^ 2 := by
  simp only [latticeMoment, shearCorrelation, Fin.prod_univ_two, Fin.prod_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, shear_lattice, mul_one]
  rw [← integral_const_mul, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only [inv_pow, div_inv_eq_mul]
  ring

/-- Formula (2), first limit, in the original lattice state. -/
theorem shear_limit (ht : HasStressTwoPoint ν z ℓ C K) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 6 * shearCorrelation ν n / ℓ.1 ^ 2)
      atTop (𝓝 (2 * C)) := by
  obtain ⟨he, hl⟩ := ht axis axis_ne shear shear shear_symmetric shear_trace
    shear_symmetric shear_trace
  rw [radius_axis, one_pow, div_one, shear_inversion, shear_norm, mul_comm C] at he
  have hu : Tendsto (fun a => latticePoint a (roundSite a axis)) (𝓝[>] 0) (𝓝 axis) :=
    sample_tendsto (x := ![axis]) (p := sample ![axis]) (fun _ ha => nearest _ ha) 0
  have ha : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  rw [← he]
  refine ((hl (fun a => roundSite a axis) hu).comp ha).congr fun n => ?_
  simp only [Function.comp_apply, round_axis, shear_at_spacing]

theorem shear_eventually_pos (ht : HasStressTwoPoint ν z ℓ C K) (hC : 0 < C) :
    ∀ᶠ n in atTop, 0 < shearCorrelation ν n := by
  filter_upwards [(shear_limit ht).eventually_const_lt (mul_pos zero_lt_two hC)] with n h
  exact lt_of_not_ge fun hn => h.not_ge (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn) (sq_nonneg _))

end StressTensor.Measurement
end

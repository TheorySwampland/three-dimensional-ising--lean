module

public import StressTensor.Measurement.Pair.Basic
public import StressTensor.Sampling
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Normalization
import Mathlib.Algebra.Order.Round

/-! Reading the axial shear-spin-spin moment from the separated three-point
law. The negative polarization cancels the minus sign in the lattice bond
calibration. At reciprocal integer mesh both magnetic sites are exact. -/

@[expose] public section
noncomputable section
namespace StressTensor.Measurement

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K : MixedKernel} {Δ : ℝ}

private def e : Point 2 := Pi.single 0 1

private theorem distinct_axis : (0 : Point 2) ≠ e ∧ (0 : Point 2) ≠ -e ∧ e ≠ -e := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have he := congrFun h 0 <;> norm_num [e] at he

private theorem projection_axis : contract shear (threePointTensor 0 e (-e)) = 1 := by
  have hs (x : Point 2) : radius x ^ 2 = ∑ i, x i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [shear_contract]
  norm_num [threePointTensor, hs, Fin.sum_univ_succ, Matrix.vecMulVec_apply,
    Matrix.one_apply, e, Pi.single_apply]

private theorem kernel_axis (h3 : HasMagneticThreePoint Δ K) :
    K 1 2 ![0] ![e, -e] ![(-1 : ℝ) • shear] =
      3 * Δ / Real.pi * (2 : ℝ) ^ (-2 * Δ) := by
  obtain ⟨hx, hy, hxy⟩ := distinct_axis
  have hu : radius (0 - e) = 1 := by norm_num [radius, e, Pi.single_apply, Fin.sum_univ_succ]
  have hv : radius (0 - -e) = 1 := by norm_num [radius, e, Pi.single_apply, Fin.sum_univ_succ]
  have hw : radius (e - -e) = 2 := by
    have hs : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [radius, e, Pi.single_apply, Fin.sum_univ_succ, hs]
  have hp : (2 : ℝ) ^ (3 - 2 * Δ) = 8 * (2 : ℝ) ^ (-2 * Δ) := by
    rw [show (3 : ℝ) - 2 * Δ = ((3 : ℕ) : ℝ) + -2 * Δ by push_cast; ring,
      Real.rpow_add (by norm_num), Real.rpow_natCast]
    norm_num
  rw [h3 _ _ _ hx hy hxy, contract_smul_left, projection_axis, hu, hv, hw, hp]
  ring

private theorem exact_sites (n : ℕ) :
    sample ![e, -e] (n : ℝ)⁻¹ = ![Pi.single 0 (n : ℤ), -(Pi.single 0 (n : ℤ))] := by
  have hr : round (-(n : ℝ)) = -(n : ℤ) := by
    simpa only [Int.cast_neg, Int.cast_natCast] using round_intCast (α := ℝ) (-(n : ℤ))
  funext i d
  fin_cases i <;> by_cases hd : d = 0 <;>
    simp [sample, roundSite, e, hd, div_inv_eq_mul, hr]

/-- The identity is for ordinary lattice moments, with no disconnected
subtractions and no normalization of the spin law. -/
theorem shear_spin_reading (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (ℓ : ℝ × ℝ) (n : ℕ) :
    latticeMoment ν z ℓ (n : ℝ)⁻¹ ![0]
        ![Pi.single 0 (n : ℤ), -(Pi.single 0 (n : ℤ))] ![(-1 : ℝ) • shear] =
      (n : ℝ) ^ 3 * (z (n : ℝ)⁻¹ : ℝ) ^ 2 * shearSpinCorrelation ν n / ℓ.1 := by
  simp only [latticeMoment, shearSpinCorrelation, Fin.prod_univ_one, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, contract_smul_left, shear_lattice]
  rw [← integral_const_mul, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only [inv_pow, div_inv_eq_mul]
  ring

/-- The signed three-point amplitude at the two opposite axial spin sites.
Dividing by the unit-normalized magnetic two-point reading eliminates z². -/
theorem tendsto_shear_spin (hl : HasSeparatedLimit ν z ℓ K) (h3 : HasMagneticThreePoint Δ K) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 3 * (z (n : ℝ)⁻¹ : ℝ) ^ 2 *
      shearSpinCorrelation ν n / ℓ.1) atTop (𝓝 (3 * Δ / Real.pi * (2 : ℝ) ^ (-2 * Δ))) := by
  obtain ⟨hx, hy, hxy⟩ := distinct_axis
  have hh := hl 1 2 ![0] ![e, -e] (separated_triple hx hy hxy) ![(-1 : ℝ) • shear]
    (sample ![0]) (sample ![e, -e]) (fun _ ha => ⟨nearest _ ha, nearest _ ha⟩)
  have ht : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  have h0 (a : ℝ) : sample ![0] a = ![0] := by
    funext i d
    fin_cases i
    simp [sample, roundSite]
  rw [kernel_axis h3] at hh
  refine (hh.comp ht).congr fun n => ?_
  rw [Function.comp_apply, h0, exact_sites, shear_spin_reading]

/-- In the positive calibration the ordinary four-spin reading has a
definite sign at all sufficiently large integer separations. -/
theorem eventually_shear_spin_pos (hl : HasSeparatedLimit ν z ℓ K)
    (h3 : HasMagneticThreePoint Δ K) (hd : 0 < Δ) (hD : 0 < ℓ.1) :
    ∀ᶠ n in atTop, 0 < shearSpinCorrelation ν n := by
  have hp : 0 < 3 * Δ / Real.pi * (2 : ℝ) ^ (-2 * Δ) := by positivity
  filter_upwards [(tendsto_shear_spin hl h3).eventually_const_lt hp] with n h
  exact lt_of_not_ge fun hn => h.not_ge (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn) hD.le)

/-- The magnetic field units cancel, even if their slowly varying part
has no limit. This is the second limit in the axial reading (2). -/
theorem tendsto_shear_spin_ratio (hl : HasSeparatedLimit ν z ℓ K)
    (h3 : HasMagneticThreePoint Δ K)
    (hq : Tendsto (fun n : ℕ => (z (n : ℝ)⁻¹ : ℝ) ^ 2 * axialSpinCorrelation ν (2 * n))
      atTop (𝓝 ((2 : ℝ) ^ (-2 * Δ)))) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 3 * shearSpinCorrelation ν n /
      (ℓ.1 * axialSpinCorrelation ν (2 * n))) atTop (𝓝 (3 * Δ / Real.pi)) := by
  have hp : (2 : ℝ) ^ (-2 * Δ) ≠ 0 := by positivity
  have ht := (tendsto_shear_spin hl h3).div hq hp
  rw [mul_div_cancel_right₀ _ hp] at ht
  refine ht.congr fun n => ?_
  rw [Pi.div_apply, div_div, mul_comm ((n : ℝ) ^ 3), mul_assoc, mul_left_comm ℓ.1,
    mul_div_mul_left _ _ (pow_ne_zero 2 (z (n : ℝ)⁻¹).property.ne')]

end StressTensor.Measurement
end

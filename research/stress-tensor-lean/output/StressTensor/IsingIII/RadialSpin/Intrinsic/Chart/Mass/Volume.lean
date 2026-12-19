module

public import StressTensor.IsingIII.DoubleCone.Euclidean.Identity
import StressTensor.Shear.Fusion.Probe
import UniqueCFT.Conformal.Kelvin.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! The absolute Jacobian of k splits into the volume factor of a
twofold dilation and the Jacobian of inversion around the pole. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.IsingIII.DoubleCone
open scoped Topology

open UniqueCFT.Radial Matrix

private theorem ae_not_point (a : Point 2) : ∀ᵐ x ∂volume, x ≠ a := by
  rw [ae_iff]
  simp

private theorem integral_inversion (g : Point 2 → ℝ) :
    (∫ y, g y) = ∫ x, (radius x ^ 2)⁻¹ ^ 3 * g (Kelvin.inv x) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Point 2)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 3 => (volume : Measure ℝ))
  let U := {x : Point 2 | x ≠ 0}
  have hu : MeasurableSet U := (measurableSet_singleton (0 : Point 2)).compl
  have hi : Kelvin.inv '' U = U := by
    have h (x : Point 2) (hx : x ∈ U) : Kelvin.inv x ∈ U := mt Kelvin.inv_eq_zero.mp hx
    exact Set.Subset.antisymm (Set.image_subset_iff.mpr fun x => h x)
      (fun x hx => ⟨Kelvin.inv x, h x hx, Kelvin.inv_inv x⟩)
  have hv : volume.restrict U = volume := Measure.restrict_eq_self_of_ae_mem (ae_not_point 0)
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume hu
    (f' := Kelvin.derivative) (fun _ hx => (Kelvin.hasFDerivAt_inv hx).hasFDerivWithinAt)
    Kelvin.inv_bijective.1.injOn g
  rw [hi, hv] at he
  rw [he]
  refine integral_congr_ae ?_
  filter_upwards [ae_not_point 0] with x hx
  rw [Kelvin.abs_det hx, smul_eq_mul]

private def normal : Point 2 := ![1, 1, 0]
private def shift : Point 2 := ![1, 0, 0]

private theorem k_split {z : Point 2} (hz : z ≠ ex) :
    k z = (2 : ℝ) • (mirror normal).motion (Kelvin.inv (z - ex)) - shift := by
  have hu : sqLength normal = 2 := by
    change (∑ i : Fin 3, normal i * normal i) = 2
    rw [Fin.sum_univ_three]
    norm_num [normal]
  have hv (x : Point 2) : x ⬝ᵥ normal = x 0 + x 1 := by
    change (∑ i : Fin 3, x i * normal i) = _
    rw [Fin.sum_univ_three]
    norm_num [normal]
  rw [k, h_kelvin hz, mirror_apply, hu, hv]
  generalize Kelvin.inv (z - ex) = u
  funext i
  fin_cases i <;> norm_num [normal, shift, rho, ex,
    vecHead, vecTail]

theorem k_volume (g : Point 2 → ℝ) :
    (∫ y, g y) = ∫ z, euclideanScale z ^ 3 * g (k z) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Point 2)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 3 => (volume : Measure ℝ))
  let F := fun y : Point 2 => (2:ℝ)^3 * g ((2:ℝ) • y - shift)
  have hF : (∫ y, F ((mirror normal).motion y)) = ∫ y, g y := by
    have hr : (∫ y, F ((mirror normal).motion y)) = ∫ y, F y :=
      (Shear.Fusion.rigid_volume (mirror normal)).integral_comp
        (mirror normal).motion.toMeasurableEquiv.measurableEmbedding F
    have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
    rw [hr]
    unfold F
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
      (fun y => g (y - shift)) 2 (hR := zero_le_two), hd, smul_eq_mul,
      mul_inv_cancel_left₀ (by norm_num), integral_sub_right_eq_self]
  rw [← hF, integral_inversion, ← integral_sub_right_eq_self _ ex]
  apply integral_congr_ae
  filter_upwards [ae_not_point ex] with z hz
  simp only [F, k_split hz, euclideanScale, euclideanDenom_eq, div_eq_mul_inv, mul_pow]
  ring

theorem k_mass_of_apply (Δ : ℝ) {f g : RealTest}
    (he : ∀ x, x ≠ ex → g (k x) = euclideanScale x ^ (Δ - 3) * f x) :
    (∫ y, g y) = ∫ x, euclideanScale x ^ Δ * f x := by
  rw [k_volume]
  refine integral_congr_ae ?_
  filter_upwards [ae_not_point ex] with x hx
  have hp := euclideanScale_pos hx
  rw [he x hx, Real.rpow_sub hp, Real.rpow_ofNat (euclideanScale x) 3, ← mul_assoc]
  rw [mul_comm (euclideanScale x ^ 3), div_mul_cancel₀ _ (pow_ne_zero 3 hp.ne')]

end StressTensor.IsingIII.RadialSpin.Intrinsic
end

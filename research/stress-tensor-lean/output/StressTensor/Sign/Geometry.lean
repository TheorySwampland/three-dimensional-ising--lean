module

public import StressTensor.Primary.Basic
public import StressTensor.Measurement.Pair.Basic
public import StressTensor.ThreePoint.Weight
public import UniqueCFT.Conformal.Radial.Cubic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A magnetic pair symmetric about the origin and a transverse unit stress.
The two equal denominators remove all dependence of the inverted
direction on the separation. -/

@[expose] public section
noncomputable section
namespace StressTensor.Sign

open Filter Matrix QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT (radius_sq_eq_dotProduct)
open UniqueCFT.Radial (axis radius_axis axis_dot axis_other)
open StressTensor.Measurement (shear shear_contract shear_symmetric shear_trace shear_norm)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {Δ c C r : ℝ} {K : MixedKernel} {u e : Point 2}

theorem polarized :
    Primary.shear (axis 0) (axis 1) = shear := by
  rw [Primary.shear, shear, Matrix.single_eq_single_vecMulVec_single,
    Matrix.single_eq_single_vecMulVec_single]
  rfl

theorem unit_ne (he : radius e = 1) : e ≠ 0 := by
  rintro rfl
  norm_num [radius] at he

theorem transverse (hu : radius u = 1) (he : radius e = 1) (ho : u ⬝ᵥ e = 0)
    (r : ℝ) : radius (u - r • e) ^ 2 = 1 + r^2 := by
  rw [radius_sq_eq_dotProduct, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_comm e u,
    ← radius_sq_eq_dotProduct, ← radius_sq_eq_dotProduct, ho, hu, he]
  simp only [smul_eq_mul]
  ring

theorem transverse_neg (hu : radius u = 1) (he : radius e = 1) (ho : u ⬝ᵥ e = 0)
    (r : ℝ) : radius (u - -(r • e)) ^ 2 = 1 + r^2 := by
  simpa only [neg_smul,neg_sq] using transverse hu he ho (-r)

theorem transverse_product (hu : radius u = 1) (he : radius e = 1) (ho : u ⬝ᵥ e = 0)
    (r : ℝ) : radius (u - r • e)^3 * radius (u - -(r • e))^3 = (1 + r^2)^3 := by
  have hp : radius (u - r • e) = radius (u - -(r • e)) :=
    (sq_eq_sq₀ (show 0 ≤ radius (u-r • e) from Real.sqrt_nonneg _)
      (show 0 ≤ radius (u - -(r • e)) from Real.sqrt_nonneg _)).mp
      ((transverse hu he ho r).trans (transverse_neg hu he ho r).symm)
  rw [← mul_pow, ← hp, ← sq, transverse hu he ho]

theorem antipodal_distance (he : radius e = 1) (hr : 0 < r) :
    radius (r • e - -(r • e)) = 2*r := by
  rw [sub_neg_eq_add, ← two_smul ℝ, smul_smul, ThreePoint.scaled_radius (by positivity),
    he, mul_one]

theorem three_tensor (hu : radius u = 1) (he : radius e = 1) (ho : u ⬝ᵥ e = 0)
    (hr : 0 < r) :
    threePointTensor u (r • e) (-(r • e)) = vecMulVec e e - (1/3:ℝ) • (1:Tensor) := by
  have hs (x : Point 2) : radius (x-u)^2 = radius (u-x)^2 := by
    rw [← neg_sub u x]
    rw [radius_sq_eq_dotProduct,radius_sq_eq_dotProduct,neg_dotProduct,dotProduct_neg,neg_neg]
  let d := (2*r)/(1+r^2)
  have hd : 0 < d := by unfold d; positivity
  have hv : (1+r^2)⁻¹ • (r • e - u) - (1+r^2)⁻¹ • (-(r • e) - u) = d • e := by
    rw [← smul_sub, sub_sub_sub_cancel_right, sub_neg_eq_add, ← two_smul ℝ, smul_smul, smul_smul]
    unfold d
    congr 1
    ring
  simp only [threePointTensor, hs, transverse hu he ho r, transverse_neg hu he ho r, hv]
  rw [ThreePoint.scaled_radius hd,he,mul_one,smul_vecMulVec,vecMulVec_smul,smul_smul,
    smul_smul, mul_assoc, ← sq, inv_mul_cancel₀ (pow_ne_zero _ hd.ne'), one_smul]

theorem transverse_distinct (hu : radius u = 1) (he : radius e = 1) (ho : u ⬝ᵥ e = 0)
    (hr : 0 < r) : u ≠ r • e ∧ u ≠ -(r • e) ∧ r • e ≠ -(r • e) := by
  have hz : radius 0 = 0 := by simp [radius]
  constructor
  · intro ha
    have h := transverse hu he ho r
    rw [ha,sub_self,hz] at h
    nlinarith
  constructor
  · intro ha
    have h := transverse_neg hu he ho r
    rw [ha,sub_self,hz] at h
    nlinarith
  intro ha
  have h := antipodal_distance he hr
  rw [sub_eq_zero.mpr ha,hz] at h
  linarith

theorem transverse_inversion : transform (inversionMatrix (axis 2)) shear = shear := by
  rw [← polarized, Primary.shear, transform, mul_sub, sub_mul]
  change transform (inversionMatrix (axis 2)) (vecMulVec (axis 0) (axis 0)) -
    transform (inversionMatrix (axis 2)) (vecMulVec (axis 1) (axis 1)) = _
  have he (i : Fin 3) (hi : i ≠ 2) :
      (inversionMatrix (axis 2)).mulVec (axis i) = axis i := by
    rw [TwoPoint.reflection_apply, axis_dot, axis_other hi, mul_zero, zero_smul, sub_zero]
  rw [TwoPoint.transform_dyad,TwoPoint.transform_dyad,he 0 (by decide),he 1 (by decide)]

end StressTensor.Sign
end

module

public import StressTensor.IsingIII.RadialSpin.Odd.Automatic.Inversion.Pair
public import StressTensor.IsingIII.RadialSpin.Odd.Component.Entry
public import StressTensor.Conservation.Inversion.Covariance
import StressTensor.Shear.Matrix.Single
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The reflected pairing for the entries of a spin-two mode. Clearing
the two reflection denominators gives the polynomial frame used by
the inversion law for the divergence. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Automatic

open Filter UniqueCFT UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Conservation.Inversion
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {u v : Space μ} {x : Point 2}

variable (W : Tensor →ₗ[ℝ] Space μ) {ε : ℝ}

private theorem transformed_entry (Q : Tensor) (k l i j : Fin 3) :
    transform Q (Matrix.single k l 1) i j = Q i k * Q j l := by
  rw [transform, Matrix.single_eq_single_vecMulVec_single, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.vecMul_transpose, Matrix.mulVec_single_one,
    Matrix.mulVec_single_one, Matrix.vecMulVec_apply]
  rfl

private theorem frame_read (R : Space μ →ₗ[ℝ] ℝ) (hx : x ≠ 0) (k l : Fin 3) :
    contraction x (fun i j => R (entries W i j)) k l =
      sqLength x ^ 2 * R (W (transform (householder x) (Matrix.single k l 1))) := by
  have hi : inversionMatrix x = householder x := by
    rw [inversionMatrix, householder, radius_sq]
  rw [sum_entries W (transform _ _)]
  simp only [contraction, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [frame_eq x hx, frame_eq x hx, hi, transformed_entry]
  ring

/-- Polynomial form of Kelvin covariance, valid for either sign of the
reflection. Only the primary at zero is required to obey a lowering law. -/
theorem reflected_pullback
    (hm : ∀ A, Mode hcf.1 3 (W A))
    (hr : ∀ w ≠ 0, ∀ A, W (transform (householder w) A) = ε • reflect hμ w (W A))
    (hv : UniqueCFT.Radial.Primary hμ hcf.1 d v)
    (hx : x ≠ 0) (hx' : radius x < 1/4) (k l : Fin 3) :
    pullback (fun i j z => ⟪insertAt hμ hcf.1 3 (entries W i j) z (1/4),
        insertAt hμ hcf.1 d v 0 (1/4)⟫) k l x =
      ε * sqLength x ^ 5 *
        (sqLength x ^ (d - 3) * ⟪entries W k l, fieldAt hμ hcf.1 d v x⟫) := by
  let F := insertAt hμ hcf.1 d v 0 (1/4)
  let R : Space μ →ₗ[ℝ] ℝ := ((1/4:ℝ)^(3:ℝ))⁻¹ •
    (Shear.Element.read hμ hcf.1 (Kelvin.inv x) (1/4) F).toLinearMap
  have he (w : Space μ) : R w = ⟪insertAt hμ hcf.1 3 w (Kelvin.inv x) (1/4), F⟫ := by
    rw [insertAt, real_inner_smul_left, ← Shear.Element.read_apply]
    rfl
  change contraction x (fun i j => ⟪insertAt hμ hcf.1 3 (entries W i j) (Kelvin.inv x) (1/4), F⟫)
    k l = _
  simp_rw [← he]
  rw [frame_read W R hx, hr x hx, map_smul, smul_eq_mul, he]
  unfold F entries
  rw [reflected_pair hμ hcf (hm _) hv hx hx', Real.rpow_sub (sqLength_pos hx),
    show sqLength x ^ (3:ℝ) = sqLength x ^ 3 by simp]
  have hn := (sqLength_pos hx).ne'
  field_simp

end StressTensor.IsingIII.RadialSpin.Odd.Automatic
end

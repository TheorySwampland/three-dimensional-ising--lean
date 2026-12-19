module

public import StressTensor.IsingIII.TTT.Wick.Scalar.Jet
public import StressTensor.Conservation.Inversion.Chain
public import StressTensor.Primary.Cocycle.Rotation

/-! The inverse differential of inversion is polynomial in the original
position. Its derivative accounts for the pure trace of the Hessian. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick.Scalar

open Filter QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick
open StressTensor.TwoPoint
open StressTensor.Conservation.Inversion (row row_eq row_radial frame_eq derivative_row
  differentiable_inv differentiable_sq derivative_sq)
open scoped Topology ContDiff

variable {x : Point 2}

theorem row_reflection (hx : x ≠ 0) (i : Index) :
    row x i = radius x ^ 2 • (inversionMatrix x).transpose.mulVec (Pi.single i 1) := by
  rw [Matrix.mulVec_single_one, radius_sq]
  exact funext (frame_eq x hx i)

theorem kelvin_derivative (hx : x ≠ 0) (i : Index) :
    fderiv ℝ Kelvin.inv (Kelvin.inv x) (Pi.single i 1) = row x i := by
  rw [Primary.Cocycle.inv_differential (inv_ne hx), ← radius_sq, Kelvin.radius_inv hx,
    reflection_inv hx, row_reflection hx, reflection_symm, inv_pow, inv_inv]

theorem radius_diff (hx : x ≠ 0) : DifferentiableAt ℝ radius x := by
  have he : radius = fun y => Real.sqrt (sqLength y) := by
    funext y
    rw [← radius_sq, Real.sqrt_sq (show 0 ≤ radius y from Real.sqrt_nonneg _)]
  rw [he]
  exact (differentiable_sq x).sqrt (sqLength_pos hx).ne'

theorem radius_row (hx : x ≠ 0) (i : Index) :
    fderiv ℝ radius x (row x i) = -radius x * x i := by
  have hs : sqLength = fun y => radius y ^ 2 := funext fun y => (radius_sq y).symm
  have hh := derivative_sq x (row x i)
  rw [row_radial, hs, fderiv_fun_pow 2 (radius_diff hx), smul_apply, smul_eq_mul] at hh
  norm_num at hh
  apply mul_left_cancel₀ (radius_pos_of_ne _ hx).ne'
  linarith only [hh]

theorem row_diff (x : Point 2) (j : Index) :
    DifferentiableAt ℝ (fun u => row u j) x := by
  simp only [row_eq]
  exact ((differentiable_sq x).smul_const _).sub
    (((hasFDerivAt_apply (𝕜 := ℝ) j x).differentiableAt.const_mul 2).smul
      (differentiableAt_id (𝕜 := ℝ) (x := x)))

theorem row_entry (x : Point 2) (i j : Index) :
    row x i j = sqLength x * (1 : Tensor) i j - 2 * x i * x j := by
  simp only [Conservation.Inversion.row, Conservation.Inversion.frame,
    Conservation.Inversion.delta, Matrix.one_apply]

theorem row_derivative (x : Point 2) (i j : Index) :
    fderiv ℝ (fun u => row u j) x (row x i) =
      (-2 * x i) • row x j + (-2 * x j) • row x i +
        (-2 * sqLength x * (1 : Tensor) i j) • x := by
  have hc := (hasFDerivAt_apply (𝕜 := ℝ) j x).differentiableAt
  have he : (fun u => row u j) =
      (fun u => sqLength u • Conservation.Inversion.basis j - (2 * u j) • u) :=
    funext fun u => row_eq u j
  have hv : DifferentiableAt ℝ (fun u : Point 2 => u) x := differentiableAt_id
  have hb : DifferentiableAt ℝ (fun u : Point 2 => (2 * u j) • u) x :=
    (hc.const_mul 2).smul hv
  rw [he, fderiv_fun_sub ((differentiable_sq x).smul_const _) hb,
    fderiv_smul_const (differentiable_sq x), fderiv_fun_smul (hc.const_mul 2) hv,
    fderiv_fun_id, fderiv_const_mul hc,
    (hasFDerivAt_apply j x).fderiv]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, derivative_sq,
    row_radial, row_entry]
  rw [row_eq x j]
  module

end StressTensor.IsingIII.TTT.Wick.Scalar
end

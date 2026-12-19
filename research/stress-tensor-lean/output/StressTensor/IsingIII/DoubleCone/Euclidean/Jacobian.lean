module

public import StressTensor.IsingIII.DoubleCone.Euclidean.Identity
public import StressTensor.IsingIII.DoubleCone.EuclideanKernel.Frame
public import StressTensor.Primary.Cocycle.Rotation
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Determinant
public import UniqueCFT.Conformal.LowOrderInversion

/-! The derivative of h has two reflection factors. Their signs cancel
and the full Jacobian is the cube of the positive length scale. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open Matrix QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

open Filter
open scoped Topology ContDiff

variable {z : Point 2}

private theorem det_inversion {x : Point 2} (hx : x ≠ 0) : (inversionMatrix x).det = -1 := by
  have hp := radius_pos_of_ne _ hx
  rw [inversionMatrix, sub_eq_add_neg, ← neg_smul, ← smul_vecMulVec, vecMulVec_eq Unit,
    det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul,
    ← radius_sq_eq_dotProduct, neg_mul, div_mul_cancel₀ _ (pow_ne_zero _ hp.ne')]
  norm_num

theorem det_euclideanFrame (hz : z ≠ ex) : (euclideanFrame z).det = 1 := by
  have hm : rhoMatrix.det = -1 := by norm_num [rhoMatrix, det_diagonal, Fin.prod_univ_three]
  change (rhoMatrix * inversionMatrix (z - ex)).det = 1
  rw [det_mul, hm, det_inversion (sub_ne_zero.mpr hz)]
  norm_num

/-- The affine decomposition identifies the differential, including
the orientation of the spatial reflection. -/
theorem deriv_h (hz : z ≠ ex) :
    HasFDerivAt h (euclideanScale z • (euclideanFrame z).toLin'.toContinuousLinearMap) z := by
  let R := rhoMatrix.toLin'.toContinuousLinearMap
  have hn := sub_ne_zero.mpr hz
  have hd := ((Kelvin.inv_smooth hn).differentiableAt (by simp)).hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const ex)
  have hh := ((R.hasFDerivAt.comp z hd).const_smul (2 : ℝ)).sub_const ex
  have he := hh.congr_of_eventuallyEq (f₁ := h) (by
    filter_upwards [eventually_ne_nhds hz] with x hx
    simp only [id_eq, h_kelvin hx]
    rw [← rhoMatrix_mulVec]
    rfl)
  apply he.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    Primary.Cocycle.inv_differential hn, map_smul, smul_smul, euclideanScale,
    euclideanDenom_eq, radius_sq, div_eq_mul_inv]
  change _ • rhoMatrix.mulVec ((inversionMatrix (z - ex)).mulVec v) =
    _ • (rhoMatrix * inversionMatrix (z - ex)).mulVec v
  rw [mulVec_mulVec]

theorem abs_det_deriv_h (hz : z ≠ ex) :
    |(euclideanScale z • (euclideanFrame z).toLin'.toContinuousLinearMap).det| =
      euclideanScale z ^ 3 := by
  change |LinearMap.det (euclideanScale z • (euclideanFrame z).toLin')| = _
  rw [LinearMap.det_smul, LinearMap.det_toLin', det_euclideanFrame hz, mul_one,
    abs_of_pos (pow_pos (euclideanScale_pos hz) _)]
  simp

theorem abs_det_fderiv_h (hz : z ≠ ex) :
    |(fderiv ℝ h z).det| = euclideanScale z ^ 3 := by
  rw [(deriv_h hz).fderiv, abs_det_deriv_h hz]

/-- The multiplicative law for squared Euclidean separation uses exactly
one length factor at each insertion. -/
theorem h_distance_sq {u v : Point 2} (hu : u ≠ ex) (hv : v ≠ ex) :
    radius (h u - h v) ^ 2 =
      euclideanScale u * euclideanScale v * radius (u - v) ^ 2 := by
  rw [h_kelvin hu, h_kelvin hv, ← rhoMatrix_mulVec, ← rhoMatrix_mulVec, sub_sub_sub_cancel_right,
    ← smul_sub, ← mulVec_sub, radius_sq, sqLength_smul, ← radius_sq,
    StressTensor.TwoPoint.radius_mulVec rhoMatrix_orthogonal, Kelvin.inv, Kelvin.inv,
    radius_sub_inversion (sub_ne_zero.mpr hu) (sub_ne_zero.mpr hv), sub_sub_sub_cancel_right,
    euclideanScale, euclideanScale, euclideanDenom_eq, euclideanDenom_eq,
    div_pow, mul_pow]
  ring

theorem k_distance_sq {u v : Point 2} (hu : u ≠ ex) (hv : v ≠ ex) :
    radius (k u - k v) ^ 2 =
      euclideanScale u * euclideanScale v * radius (u - v) ^ 2 := by
  rw [← h_distance_sq hu hv, euclidean_square, euclidean_square]
  simp only [Pi.sub_apply, k, Matrix.cons_val_zero, Matrix.cons_val_one,
    show ![h u 1, -h u 0, h u 2] 2 = h u 2 from rfl,
    show ![h v 1, -h v 0, h v 2] 2 = h v 2 from rfl]
  ring

end StressTensor.IsingIII.DoubleCone
end

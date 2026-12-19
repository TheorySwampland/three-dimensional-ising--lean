module

public import StressTensor.IsingIII.DoubleCone.Differential.Derivative

/-! Both real-time coordinate changes preserve orientation. Their absolute
Jacobians are the cubes of their conformal scale factors. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped ContDiff Matrix.Norms.Elementwise

variable {z : Point 2}

private theorem det_scaled (M : Tensor) (c : ℝ) :
    (c • M.toLin'.toContinuousLinearMap).det = c ^ 3 * M.det := by
  change LinearMap.det (c • M.toLin') = _
  rw [LinearMap.det_smul, LinearMap.det_toLin', Module.finrank_pi, Fintype.card_fin]

/-- The determinant of the normalized differential times the scale cubed. -/
theorem det_deriv_g (hz : 0 < d z) :
    (scale z • (L z).toLin'.toContinuousLinearMap).det = scale z ^ 3 := by
  rw [det_scaled, det_L hz, mul_one]

theorem det_deriv_gInv (hz : 0 < dInv z) :
    (invScale z • (LInv z).toLin'.toContinuousLinearMap).det = invScale z ^ 3 := by
  rw [det_scaled, det_LInv hz, mul_one]

theorem abs_det_deriv_g (hz : 0 < d z) :
    |(scale z • (L z).toLin'.toContinuousLinearMap).det| = scale z ^ 3 := by
  have hs : 0 < scale z := div_pos zero_lt_two hz
  rw [det_deriv_g hz, abs_of_pos (pow_pos hs 3)]

theorem abs_det_deriv_gInv (hz : 0 < dInv z) :
    |(invScale z • (LInv z).toLin'.toContinuousLinearMap).det| = invScale z ^ 3 := by
  have hs : 0 < invScale z := div_pos zero_lt_two hz
  rw [det_deriv_gInv hz, abs_of_pos (pow_pos hs 3)]

theorem det_fderiv_g (hz : 0 < d z) : (fderiv ℝ g z).det = scale z ^ 3 := by
  rw [(deriv_g hz).fderiv, det_deriv_g hz]

theorem det_fderiv_gInv (hz : 0 < dInv z) : (fderiv ℝ gInv z).det = invScale z ^ 3 := by
  rw [(deriv_gInv hz).fderiv, det_deriv_gInv hz]

theorem abs_det_fderiv_g (hz : 0 < d z) : |(fderiv ℝ g z).det| = scale z ^ 3 := by
  rw [(deriv_g hz).fderiv, abs_det_deriv_g hz]

theorem abs_det_fderiv_gInv (hz : 0 < dInv z) : |(fderiv ℝ gInv z).det| = invScale z ^ 3 := by
  rw [(deriv_gInv hz).fderiv, abs_det_deriv_gInv hz]

end StressTensor.IsingIII.DoubleCone
end

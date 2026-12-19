module

public import StressTensor.IsingIII.DoubleCone.Euclidean.Domain
public import StressTensor.IsingIII.DoubleCone.Euclidean.Jacobian

/-! The maps, inverse maps and their length scales are smooth on
neighborhoods of every point off their respective poles. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open Matrix QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

open scoped ContDiff

variable {z : Point 2}

private theorem norm_square_smooth : ContDiff ℝ ∞ (fun u : Point 2 => radius u ^ 2) := by
  simp only [euclidean_square]
  fun_prop

theorem euclideanDenom_smooth : ContDiff ℝ ∞ euclideanDenom := by
  unfold euclideanDenom
  simp only [euclidean_square]
  fun_prop

theorem euclideanScale_smooth (hz : z ≠ ex) : ContDiffAt ℝ ∞ euclideanScale z :=
  contDiffAt_const.fun_div euclideanDenom_smooth.contDiffAt (euclideanDenom_pos hz).ne'

private theorem rho_regular : ContDiff ℝ ∞ rho := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i <;> simp [rho] <;> fun_prop

private theorem turn_regular : ContDiff ℝ ∞ (fun u : Point 2 => ![u 1, -u 0, u 2]) := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i <;> simp <;> fun_prop

private theorem unturn_regular : ContDiff ℝ ∞ (fun u : Point 2 => ![-u 1, u 0, u 2]) := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i <;> simp <;> fun_prop

theorem h_smooth (hz : z ≠ ex) : ContDiffAt ℝ ∞ h z := by
  refine contDiffAt_pi.mpr fun i => ?_
  have hd := euclideanDenom_smooth.contDiffAt (x := z)
  have hn := (euclideanDenom_pos hz).ne'
  fin_cases i
  · change ContDiffAt ℝ ∞ (fun u : Point 2 => 2 * u 0 / euclideanDenom u) z
    exact ContDiffAt.fun_div (by fun_prop) hd hn
  · change ContDiffAt ℝ ∞ (fun u : Point 2 => (1 - radius u ^ 2) / euclideanDenom u) z
    exact (contDiffAt_const.sub norm_square_smooth.contDiffAt).fun_div hd hn
  · change ContDiffAt ℝ ∞ (fun u : Point 2 => 2 * u 2 / euclideanDenom u) z
    exact ContDiffAt.fun_div (by fun_prop) hd hn

theorem k_smooth (hz : z ≠ ex) : ContDiffAt ℝ ∞ k z :=
  turn_regular.contDiffAt.comp z (h_smooth hz)

theorem hInv_smooth (hz : z ≠ -ex) : ContDiffAt ℝ ∞ hInv z :=
  rho_regular.contDiffAt.comp z ((h_smooth ((rho_ne_iff z).mpr hz)).comp z rho_regular.contDiffAt)

theorem kInv_smooth (hz : z ≠ ![-1, 0, 0]) : ContDiffAt ℝ ∞ kInv z :=
  (hInv_smooth (unturn_ne hz)).comp z unturn_regular.contDiffAt

theorem euclideanInvScale_smooth (hz : z ≠ -ex) : ContDiffAt ℝ ∞ euclideanInvScale z :=
  (euclideanScale_smooth ((rho_ne_iff z).mpr hz)).comp z rho_regular.contDiffAt

theorem kInvScale_smooth (hz : z ≠ ![-1, 0, 0]) : ContDiffAt ℝ ∞ kInvScale z :=
  (euclideanInvScale_smooth (unturn_ne hz)).comp z unturn_regular.contDiffAt

#check @det_euclideanFrame
#print axioms det_euclideanFrame
#check @deriv_h
#print axioms deriv_h
#check @abs_det_deriv_h
#print axioms abs_det_deriv_h
#check @abs_det_fderiv_h
#print axioms abs_det_fderiv_h
#check @h_distance_sq
#print axioms h_distance_sq
#check @k_distance_sq
#print axioms k_distance_sq
#check @euclideanDenom_smooth
#print axioms euclideanDenom_smooth
#check @euclideanScale_smooth
#print axioms euclideanScale_smooth
#check @h_smooth
#print axioms h_smooth
#check @k_smooth
#print axioms k_smooth
#check @hInv_smooth
#print axioms hInv_smooth
#check @kInv_smooth
#print axioms kInv_smooth
#check @euclideanInvScale_smooth
#print axioms euclideanInvScale_smooth
#check @kInvScale_smooth
#print axioms kInvScale_smooth

end StressTensor.IsingIII.DoubleCone
end

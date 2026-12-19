module

public import StressTensor.IsingIII.DoubleCone.Basic
public import Mathlib.Analysis.Matrix.Normed

/-! Smoothness of the two Lorentzian charts, their positive scale factors,
and their normalized differentials on the positive denominator domains. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped ContDiff Matrix.Norms.Elementwise

variable {z : Point 2}

theorem contDiffAt_d (z : Point 2) : ContDiffAt ℝ ∞ d z := by
  unfold d
  fun_prop

theorem contDiffAt_dInv (z : Point 2) : ContDiffAt ℝ ∞ dInv z := by
  unfold dInv
  fun_prop

theorem contDiffAt_scale (hz : 0 < d z) : ContDiffAt ℝ ∞ scale z :=
  contDiffAt_const.fun_div (contDiffAt_d z) hz.ne'

theorem contDiffAt_invScale (hz : 0 < dInv z) : ContDiffAt ℝ ∞ invScale z :=
  contDiffAt_const.fun_div (contDiffAt_dInv z) hz.ne'

theorem contDiffAt_g (hz : 0 < d z) : ContDiffAt ℝ ∞ g z := by
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i <;> simp [g] <;>
    exact ContDiffAt.fun_div (by fun_prop) (contDiffAt_d z) hz.ne'

theorem contDiffAt_gInv (hz : 0 < dInv z) : ContDiffAt ℝ ∞ gInv z := by
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i <;> simp [gInv] <;>
    exact ContDiffAt.fun_div (by fun_prop) (contDiffAt_dInv z) hz.ne'

theorem contDiffAt_L_entry (hz : 0 < d z) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (fun y => L y i j) z := by
  let u (y : Point 2) : Point 2 := ![y 0, y 1 - 1, y 2]
  have hu (k : Fin 3) : ContDiffAt ℝ ∞ (fun y => u y k) z := by
    fin_cases k <;> simp [u] <;> fun_prop
  have hv : ContDiffAt ℝ ∞ (fun y => if j = 0 then -u y j else u y j) z := by
    by_cases hj : j = 0
    · simp only [hj, ite_true]
      exact (hu 0).neg
    · simp only [hj, ite_false]
      exact hu j
  exact contDiffAt_const.mul (contDiffAt_const.sub
    (((contDiffAt_const.mul (hu i)).mul hv).fun_div (contDiffAt_d z) hz.ne'))

theorem contDiffAt_LInv_entry (hz : 0 < dInv z) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (fun y => LInv y i j) z := by
  have hd : 0 < d (rho z) := by simpa [d, dInv, rho, sub_neg_eq_add] using hz
  have hr : ContDiffAt ℝ ∞ rho z := by
    refine contDiffAt_pi.mpr fun k => ?_
    fin_cases k <;> simp [rho] <;> fun_prop
  exact (contDiffAt_const.mul ((contDiffAt_L_entry hd i j).comp z hr)).mul contDiffAt_const

theorem contDiffAt_L (hz : 0 < d z) : ContDiffAt ℝ ∞ L z :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (contDiffAt_L_entry hz i)

theorem contDiffAt_LInv (hz : 0 < dInv z) : ContDiffAt ℝ ∞ LInv z :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (contDiffAt_LInv_entry hz i)

end StressTensor.IsingIII.DoubleCone
end

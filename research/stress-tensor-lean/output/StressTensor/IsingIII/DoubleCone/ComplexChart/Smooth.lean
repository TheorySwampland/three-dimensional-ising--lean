module

public import StressTensor.IsingIII.DoubleCone.ComplexChart.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! The rational maps are complex smooth off the denominator divisor.
The scalar weight uses the principal logarithm on the right half-plane. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.ComplexChart

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RealTime.Tube

open scoped ContDiff Matrix.Norms.Elementwise Topology

variable {z : PointC}

theorem contDiffAt_dC (z : PointC) : ContDiffAt ℂ ∞ dC z := by
  unfold dC
  fun_prop

theorem contDiffAt_scaleC (hd : dC z ≠ 0) : ContDiffAt ℂ ∞ scaleC z :=
  contDiffAt_const.fun_div (contDiffAt_dC z) hd

theorem contDiffAt_gC (hd : dC z ≠ 0) : ContDiffAt ℂ ∞ gC z := by
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i <;> simp [gC] <;>
    exact ContDiffAt.fun_div (by fun_prop) (contDiffAt_dC z) hd

theorem contDiffAt_LC_entry (hd : dC z ≠ 0) (i j : Fin 3) :
    ContDiffAt ℂ ∞ (fun w => LC w i j) z := by
  let u (w : PointC) : PointC := ![w 0, w 1 - 1, w 2]
  have hu (k : Fin 3) : ContDiffAt ℂ ∞ (fun w => u w k) z := by
    fin_cases k <;> simp [u] <;> fun_prop
  have hv : ContDiffAt ℂ ∞ (fun w => if j = 0 then -u w j else u w j) z := by
    by_cases hj : j = 0
    · simp only [hj, ite_true]
      exact (hu 0).neg
    · simp only [hj, ite_false]
      exact hu j
  exact contDiffAt_const.mul (contDiffAt_const.sub
    (((contDiffAt_const.mul (hu i)).mul hv).fun_div (contDiffAt_dC z) hd))

theorem contDiffAt_LC (hd : dC z ≠ 0) : ContDiffAt ℂ ∞ LC z :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (contDiffAt_LC_entry hd i)

/-- On the right half-plane the scale has positive real part, so the
principal logarithm is valid throughout this branch. -/
theorem scaleC_re_pos (hd : 0 < (dC z).re) : 0 < (scaleC z).re := by
  have hn : dC z ≠ 0 := by intro h; simp [h] at hd
  rw [scaleC, Complex.div_re]
  norm_num
  exact div_pos (mul_pos zero_lt_two hd) (Complex.normSq_pos.mpr hn)

theorem contDiffAt_factorC (Δ : ℝ) (hd : 0 < (dC z).re) :
    ContDiffAt ℂ ∞ (factorC Δ) z := by
  have hn : dC z ≠ 0 := by intro h; simp [h] at hd
  have hs := contDiffAt_scaleC hn
  have hsl : scaleC z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (scaleC_re_pos hd))
  have hl : ContDiffAt ℂ ∞ (fun w => Complex.log (scaleC w)) z :=
    (Complex.contDiffAt_log hsl).comp z hs
  have he : ContDiffAt ℂ ∞ (fun w => Complex.exp (Complex.log (scaleC w) * ((Δ : ℂ) - 3))) z :=
    (hl.mul contDiffAt_const).cexp
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [hs.continuousAt.eventually_ne (Complex.slitPlane_ne_zero hsl)] with w hw
  exact Complex.cpow_def_of_ne_zero hw _

end StressTensor.IsingIII.DoubleCone.ComplexChart
end

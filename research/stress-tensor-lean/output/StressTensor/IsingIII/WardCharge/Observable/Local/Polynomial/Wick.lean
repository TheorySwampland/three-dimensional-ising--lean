module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Polynomial.Translate
import UniqueCFT.Field.TwoPointGeometry
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Wick rotation at a cut of arbitrary height. The real time component
picks up one factor of i, and spatial components are unchanged. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Polynomial

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open StressTensor.IsingIII.OPE.Buffered.Tube
open scoped Topology

open StressTensor.IsingIII.RealTime.Tube (wickPoint)

private theorem skew_entry (g : ConformalCharge.Generator) (i j : Fin 3) :
    g.R j i = -g.R i j :=
  congrArg (fun A => A i j) g.hR

private theorem skew_diag (g : ConformalCharge.Generator) (i : Fin 3) :
    g.R i i = 0 := by
  linarith [skew_entry g i i]

theorem wick_basis (g : ConformalCharge.Generator) (a : ℝ) (u : Point 2) (j : Fin 3) :
    (∑ k, Ward.coefficient g a k * basis k (wickPoint (u - ![a,0,0])) j) =
      (if j = 0 then Complex.I else 1) * (ConformalCharge.velocity g u j : ℂ) := by
  rw [sum_ten]
  fin_cases j <;>
    simp [Ward.coefficient, ConformalCharge.velocity, ConformalCharge.rotation,
      ConformalCharge.dilation, Matrix.vecHead, Matrix.vecTail, Matrix.mulVec, Matrix.vecMulVec,
      dotProduct, Fin.sum_univ_three,
      UniqueCFT.radius_sq_eq_dotProduct, skew_diag, skew_entry g 0 1, skew_entry g 0 2,
      skew_entry g 1 2, basis, Motion.speed, Motion.specialC, Motion.pairingC, wickPoint] <;>
    ring_nf
  all_goals
    simp [Complex.I_sq]
    ring

theorem wick_right (g : ConformalCharge.Generator) (a : ℝ) (u : Point 2) (j : Fin 3) :
    (∑ k, Ward.coefficient g a k * basis k (wickPoint ![u 0 - a, u 1, u 2]) j) =
      (if j = 0 then Complex.I else 1) * (ConformalCharge.velocity g u j : ℂ) := by
  have h : u - ![a, 0, 0] = ![u 0 - a, u 1, u 2] := by
    funext i
    fin_cases i <;> simp
  rw [← h, wick_basis]

private theorem coefficient_zero (g : ConformalCharge.Generator) :
    Ward.coefficient g 0 =
      ![Complex.I * g.b 0, (g.b 1 : ℂ), (g.b 2 : ℂ), Complex.I * g.R 0 1,
        Complex.I * g.R 0 2, (g.R 1 2 : ℂ), (g.rate : ℂ),
        -Complex.I * g.c 0, -(g.c 1 : ℂ), -(g.c 2 : ℂ)] := by
  have h : (![0, 0, 0] : Point 2) = 0 := by funext i; fin_cases i <;> rfl
  simp [Ward.coefficient, h, ConformalCharge.velocity, ConformalCharge.rotation,
    ConformalCharge.dilation, UniqueCFT.radius_sq_eq_dotProduct]

/-- The phases are inverse to the coefficients of the corresponding
Euclidean generators at the origin. -/
theorem phase_coefficient (k i : Fin 10) :
    Motion.phase k * Ward.coefficient (Motion.generator k) 0 i =
      if k = i then 1 else 0 := by
  fin_cases k <;> fin_cases i <;>
    norm_num [Motion.phase, coefficient_zero, Motion.generator, Motion.translation,
      Motion.rotation, Motion.dilation, Motion.special, Matrix.single_apply, Complex.I_mul_I]

end StressTensor.IsingIII.WardCharge.Observable.Local.Polynomial
end

module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Polynomial.Coefficient
import Mathlib.Tactic.Ring

/-! Change of origin for the complexified real-time Ward basis. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Polynomial

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open StressTensor.IsingIII.OPE.Buffered.Tube
open scoped Topology

open StressTensor.IsingIII.RealTime.Tube (realPoint)

theorem sum_ten (f : Fin 10 → ℂ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp [Fin.sum_univ_succ, add_assoc]

theorem basis_add (k : Fin 10) (z w : Fin 3 → ℂ) (j : Fin 3) :
    basis k (z + w) j = ∑ l, coeff k l z * basis l w j := by
  rw [sum_ten]
  fin_cases k <;> fin_cases j <;>
    simp [basis, Motion.speed, Motion.specialC, Motion.pairingC, coeff, entry, Factor.eval] <;>
    ring

theorem velocity_add (k : Fin 10) (x y : Point 2) (j : Fin 3) :
    Ward.velocity k (x + y) j = ∑ l, (entry k l).real x * Ward.velocity l y j := by
  have h : realPoint (x + y) = realPoint x + realPoint y := by
    funext i
    simp [realPoint]
  apply Complex.ofReal_injective
  rw [← basis_real, h, basis_add, Complex.ofReal_sum]
  simp only [coeff_real, basis_real, Complex.ofReal_mul]

end StressTensor.IsingIII.WardCharge.Observable.Local.Polynomial
end

module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Polynomial.Basic
import StressTensor.IsingIII.OPE.Buffered.Tube.Motion.Wick.Main

/-! Holomorphic and real smooth components of the extended Ward velocities. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Polynomial

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open StressTensor.IsingIII.OPE.Buffered.Tube
open scoped Topology
open scoped ContDiff

theorem basis_differentiable (k : Fin 10) (j : Fin 3) :
    Differentiable ℂ (fun z => basis k z j) :=
  Motion.differentiable_speed k j

theorem basis_smooth (k : Fin 10) (j : Fin 3) :
    ContDiff ℝ ∞ (fun z => basis k z j) := by
  fin_cases k <;> fin_cases j <;>
    simp [basis, Motion.speed, Motion.specialC, Motion.pairingC] <;> fun_prop

end StressTensor.IsingIII.WardCharge.Observable.Local.Polynomial
end

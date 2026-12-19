module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Contract.Basic
public import QFTInfra.WightmanAxiom.CovariantTensor
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward.Definition.Geometry

/-! The ten prescribed real-time generators and their window charges. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Contract

open QFTInfra.Foundation (Point)
open QFTInfra.WightmanAxiom (JointField)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime

/-- The Ward velocity in complex components, in the prescribed generator order. -/
def realBasis (k : Fin 10) (x : Point 2) (i : Fin 3) : ℂ := Ward.velocity k x i

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {Λ : Type*}

/-- Integrate the time component of the current against a real product window. -/
def charge (Y : JointField 2 H Λ) (τ : JointField.TensorLabel 2 Λ)
    (k : Fin 10) (h : Current.Time) (η : Current.Space) : Module.End ℂ Y.domain :=
  current (fun i j => Y.act (τ i j)) (realBasis k) 0 (Current.window h η)

theorem charge_eq_sum (Y : JointField 2 H Λ) (τ : JointField.TensorLabel 2 Λ)
    (k : Fin 10) (h : Current.Time) (η : Current.Space) :
    charge Y τ k h η =
      ∑ j, Y.act (τ 0 j) (weight (realBasis k) j (Current.window h η)) :=
  current_apply (fun i j => Y.act (τ i j)) (realBasis k) 0 _

#check @realBasis
#print axioms realBasis
#check @charge
#print axioms charge
#check @charge_eq_sum
#print axioms charge_eq_sum

end StressTensor.IsingIII.WardCharge.Observable.Local.Contract
end

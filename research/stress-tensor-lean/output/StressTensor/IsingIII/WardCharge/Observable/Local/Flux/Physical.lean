module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward.Definition
public import StressTensor.IsingIII.WardCharge.Observable.Local.Flux.Slot

/-! Read the Euclidean current with the labels of the given joint
distribution. Only the inserted stress component has its Wick factor
removed. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Flux

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff
open QFTInfra.WightmanAxiom
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open ConformalCharge (Generator)

variable {Λ : Type*}

/-- Contraction of the Euclidean stress with a conformal generator. -/
def physical (K : SeparatedKernel Λ) (τ : JointField.TensorLabel 2 Λ)
    {n : ℕ} (l : Fin n → Λ) (x : Config 2 n) (g : Generator) : Current :=
  fun u i => ∑ j, (ConformalCharge.velocity g u j : ℂ) * stressComponent K τ l x u i j

/-- The reading of a single insertion is independent of the enclosing region. -/
def response (K : SeparatedKernel Λ) (τ : JointField.TensorLabel 2 Λ) :
    QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward.Response Λ :=
  fun _ l x i g => slotCharge (physical K τ l x g) x i

end StressTensor.IsingIII.WardCharge.Observable.Local.Flux
end

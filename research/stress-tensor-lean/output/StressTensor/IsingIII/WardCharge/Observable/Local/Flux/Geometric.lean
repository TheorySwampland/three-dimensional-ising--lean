module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Flux.Law
public import StressTensor.IsingIII.WardCharge.Observable.Local.Flux.Continuity
public import StressTensor.IsingIII.WardCharge.Observable.Local.Flux.Permutation

/-! At strictly ordered configurations the action is read across cuts.
The same slot response extends continuously to every separated configuration
and realizes the flux of every admissible region. -/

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

variable {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {W : JointDistribution 2 Λ} {K : SeparatedKernel Λ} {τ : JointField.TensorLabel 2 Λ}
    {Y : JointField 2 H Λ} {M : Set (Point 2) → VonNeumannAlgebra H}
    {U : Fin 10 → ℝ → H →L[ℂ] H}

/-- The only remaining input for the geometric response is its
independent identification with the suffix variations in the tube. -/
theorem hasGeometricResponse (hK : IsContinuation W K)
    (hreg : ∀ n (l : Fin n → Λ) (x : Config 2 n) (g : Generator),
      Function.Injective x → regular (Set.range x) (physical K τ l x g))
    (hcut : ∃ P : Ward.Vectors H Λ,
      Ward.HasVectorBoundary Y P ∧ Ward.CutAction Y M U K P (response K τ)) :
    Ward.HasGeometricResponse Y M U K (response K τ) where
  continuous _ l _ := response_continuous hK hreg l
  permutation _ l _ _ hx := response_permutation hK hreg l hx
  cut := hcut

end StressTensor.IsingIII.WardCharge.Observable.Local.Flux
end

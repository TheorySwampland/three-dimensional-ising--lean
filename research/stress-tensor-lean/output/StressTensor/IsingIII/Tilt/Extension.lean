module

public import StressTensor.IsingIII.Tilt.Standard.Main
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Definition.Extension

/-! The public finite-component law uses the same direction, rapidity
and lower-index convention. Its marked unitaries give the general
covariance law before choosing a word or an ordering. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Tilt

open Filter QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport)
open scoped Topology InnerProductSpace

open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime (ExtendsStress IsTensorField)
variable {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {J : JointField 2 H RealTime.Label} {Y : JointField 2 H Λ}
    {σ : Λ} {τ : JointField.TensorLabel 2 Λ} {W : JointDistribution 2 Λ}

theorem matrix_eq (v : Circle) (t : ℝ) : L v t = QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Boost.matrix v t := rfl

theorem marked_iff : Marked Y σ τ ↔ QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Boost.Marked Y σ τ := Iff.rfl

theorem covariant_of_extension (h : ExtendsStress J Y σ τ W) : Covariant Y :=
  (marked_iff.mpr h.boosts).covariant

theorem marked_of_stress {Δ : ℝ} {V : JointDistribution 2 RealTime.Label}
    (h : IsTensorField J none RealTime.stressLabel Δ V) :
    QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Boost.Marked J none RealTime.stressLabel :=
  marked_iff.mp (marked_standard h)

end StressTensor.IsingIII.Tilt
end

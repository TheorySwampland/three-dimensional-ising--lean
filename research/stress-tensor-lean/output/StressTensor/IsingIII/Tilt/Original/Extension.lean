module

public import StressTensor.IsingIII.Tilt.Extension
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Definition

/-! The original joint field is itself an admissible extension. Its
magnetic words and stress insertions are unchanged. The boost law uses
the constant scalar coefficient and the nine entire tensor coefficients. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Tilt

open Filter QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport)
open scoped Topology InnerProductSpace

open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (Label stressLabel IsTensorField Realizes ExtendsStress doubleCone)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : JointField 2 H Label} {W : JointDistribution 2 Label} {Δ : ℝ}

/-- The field axioms suffice for the original labels. -/
theorem field_extends_self (h : IsTensorField J none stressLabel Δ W) :
    ExtendsStress J J none stressLabel W where
  regular := h.regular
  locality := h.locality
  represents := h.represents
  spectral := h.spectral
  scalar := h.scalar
  tensor := h.tensor
  magnetic _ := rfl
  stress _ _ _ _ := rfl
  boosts := marked_of_stress h

theorem realizes_extends_self [CompleteSpace H] {R : WightmanFamily 2} {K : MixedKernel}
    {M : Set (Point 2) → VonNeumannAlgebra H} (h : Realizes R Δ K J W M) :
    ExtendsStress J J none stressLabel W :=
  field_extends_self h.field

set_option pp.proofs true

#check @field_extends_self
#print axioms field_extends_self
#check @realizes_extends_self
#print axioms realizes_extends_self

end StressTensor.IsingIII.Tilt
end

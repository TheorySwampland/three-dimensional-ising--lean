module

public import StressTensor.IsingIII.Tilt.Standard.Action
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Definition.Field
public import StressTensor.IsingIII.RealTime.Joint.Locality

/-! The Lorentz clause of the shared tensor-field definition gives
marked covariance whenever the indicated scalar and tensor cover all
labels. For the magnetic field and its nine stress entries the cover
is automatic. -/

@[expose] public section
namespace StressTensor.IsingIII.Tilt

open QFTInfra.Foundation.Minkowski
open QFTInfra.WightmanAxiom (JointField JointDistribution)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime (IsTensorField)

variable {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {Δ : ℝ}

theorem marked_of_tensorField {J : JointField 2 H Λ} {σ : Λ}
    {τ : JointField.TensorLabel 2 Λ} {W : JointDistribution 2 Λ}
    (h : IsTensorField J σ τ Δ W)
    (cover : ∀ l, l = σ ∨ ∃ i j, l = τ i j) : Marked J σ τ :=
  marked_of_lorentz h.lorentz cover

theorem standard_cover (l : RealTime.Label) :
    l = none ∨ ∃ i j, l = RealTime.stressLabel i j := by
  cases l with
  | none => exact .inl rfl
  | some a => exact .inr ⟨a.1, a.2, rfl⟩

variable {J : JointField 2 H RealTime.Label}

/-- The standard labels require only the common real Lorentz action. -/
theorem marked_standard_of_lorentz
    (h : ∀ A, IsProperOrthochronous A → ∃ V, J.Preserves V ∧
      J.TransformsScalar V A none ∧ J.TransformsTensor V A RealTime.stressLabel) :
    Marked J none RealTime.stressLabel :=
  marked_of_lorentz h standard_cover

theorem marked_standard {W : JointDistribution 2 RealTime.Label}
    (h : IsTensorField J none RealTime.stressLabel Δ W) : Marked J none RealTime.stressLabel :=
  marked_of_tensorField h standard_cover

end StressTensor.IsingIII.Tilt

open StressTensor.IsingIII.Tilt
set_option pp.proofs true

#check @QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.IsTensorField.lorentz
#check @StressTensor.IsingIII.RealTime.stressLabel
#check @marked_of_tensorField
#check @standard_cover
#check @marked_standard_of_lorentz
#check @marked_standard

#print axioms marked_of_tensorField
#print axioms standard_cover
#print axioms marked_standard_of_lorentz
#print axioms marked_standard

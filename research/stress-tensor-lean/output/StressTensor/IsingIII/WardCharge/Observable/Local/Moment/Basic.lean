module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Action.Word
public import StressTensor.IsingIII.WardCharge.Observable.Local.Current.Basic
public import QFTInfra.WightmanAxiom.LocalAlgebra
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Ward
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward.Definition.Geometry

/-! A Ward variation tested in one slot of a magnetic vacuum moment. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Moment

open QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {Λ : Type*}

/-- The spectators on either side of the marked slot are arbitrary compact
real magnetic tests. Only the marked test needs the chosen charge window. -/
def Holds (Y : JointField 2 H Λ) (σ : Λ) (Δ : ℝ) (k : Fin 10) (Q : Module.End ℂ Y.domain)
    (h₀ : Current.Time) (η₀ : Current.Space) : Prop :=
  ∀ (n : ℕ) (f : Fin n → RealTest), IsCompactFamily f → ∀ (i : Fin n) (d : RealTest),
    (∀ x, d x = (Δ - 3) * Ward.weight k x * f i x - fderiv ℝ (f i) x (Ward.velocity k x)) →
    Current.Admissible (tsupport ⇑(f i)) h₀ η₀ →
    let A := fun j => Y.act σ (JointField.complexify (f j))
    ⟪Y.vacuum.val, ((List.ofFn (Function.update A i (variation Q (A i)))).prod Y.vacuum).val⟫_ℂ =
      ⟪Y.vacuum.val, Y.scalarVector σ (List.ofFn (Function.update f i d))⟫_ℂ

#check @Holds
#print axioms Holds

end StressTensor.IsingIII.WardCharge.Observable.Local.Moment
end

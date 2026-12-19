module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Polynomial.Coefficient
public import StressTensor.IsingIII.WardCharge.Observable.Local.Contract.Basis
public import StressTensor.IsingIII.WardCharge.Observable.Local.Separation.Relative
public import StressTensor.IsingIII.OPE.Buffered.Tube.Relative.Cut

/-! A marked insertion with a fixed relative window. The translation
coefficients are evaluated at the marked point. For a scalar reading
the point may be measured from a different time origin than the full
tube, as happens when the right word is placed at a cut. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Insertion

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTInfra.WickRotationReconstruction QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open OPE.Buffered.Tube
open Current (Time Space)
open scoped Topology SchwartzMap InnerProductSpace

variable {n m : ℕ} {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Y : JointField 2 H Λ} {W : JointDistribution 2 Λ}

/-- The centred window carries one component of a basis velocity. -/
def window (h : Time) (η : Space) (r : Fin 10) (j : Fin 3) : Current.Test :=
  Contract.weight (Contract.realBasis r) j (Current.window h η)

def reading (W : JointDistribution 2 Λ) (τ : JointField.TensorLabel 2 Λ)
    (l : Fin n → Λ) (i : Fin n) (h : Time) (η : Space) (r : Fin 10) (j : Fin 3)
    (b : Bool) (z : Position n) : ℂ :=
  point (relative (Separation.branch W l (τ 0 j) i b) b i (window h η r j)) z

/-- The commutator in a scalar vacuum distribution. -/
def scalar (W : JointDistribution 2 Λ) (τ : JointField.TensorLabel 2 Λ)
    (l : Fin n → Λ) (i : Fin n) (h : Time) (η : Space) (k : Fin 10)
    (z : Position n) (p : Fin 3 → ℂ) : ℂ :=
  Complex.I * ∑ j, ∑ r, Polynomial.coeff k r p *
    (reading W τ l i h η r j false z - reading W τ l i h η r j true z)

variable (hY : Y.IsRegular) (hw : Y.Represents W) (τ : JointField.TensorLabel 2 Λ)
    (l : Fin n → Λ) (i : Fin n) (h : Time) (η : Space)

/-- The two orders are vector-valued distributions in the same space. -/
def branch (r : Fin 10) (j : Fin 3) (b : Bool) : Test 2 n →L[ℂ] H :=
  relativeVector (distribution hY hw ((slot b i).insertNth (τ 0 j) l)) b i (window h η r j)

/-- The marked word after analytic continuation. -/
def vector (k : Fin 10) (z : Position n) : H :=
  Complex.I • ∑ j, ∑ r, Polynomial.coeff k r (z i) •
    (point (branch hY hw τ l i h η r j false) z - point (branch hY hw τ l i h η r j true) z)

/-- On the real edge the polynomial is a Schwartz multiplier on the
marked test, not on the other letters. -/
def tested (k : Fin 10) (f : Fin n → RealTest) : H :=
  Complex.I • ∑ j, ∑ r,
    let F := realTensor (Function.update f i (Polynomial.weighted k r (f i)))
    branch hY hw τ l i h η r j false F - branch hY hw τ l i h η r j true F

end StressTensor.IsingIII.WardCharge.Observable.Local.Insertion
end

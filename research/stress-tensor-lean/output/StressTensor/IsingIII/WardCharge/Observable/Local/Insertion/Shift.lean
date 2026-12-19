module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Insertion.Basic
public import StressTensor.IsingIII.WardCharge.Observable.Local.Polynomial.Wick
public import StressTensor.IsingIII.WardCharge.Observable.Local.Contract.Generator

/-! Contract the ten basis readings with one complex set of coefficients.
Only the spacetime displacement is smeared. In particular the marked
point and the external tube use independent time origins. -/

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

open StressTensor.IsingIII.RealTime.Tube (realPoint)

variable (W : JointDistribution 2 Λ) (τ : JointField.TensorLabel 2 Λ)
    (l : Fin n → Λ) (i : Fin n) (h : Time) (η : Space)
    (c : Fin 10 → ℂ) (p : Fin 3 → ℂ)

def speed (c : Fin 10 → ℂ) (p : Fin 3 → ℂ) (j : Fin 3) (w : Fin 3 → ℂ) : ℂ :=
  ∑ k, c k * Polynomial.basis k (p + w) j

def weightedWindow (h : Time) (η : Space) (c : Fin 10 → ℂ) (p : Fin 3 → ℂ)
    (j : Fin 3) : Current.Test :=
  ∑ k, c k • ∑ r, Polynomial.coeff k r p • window h η r j

theorem weightedWindow_apply (j : Fin 3) (w : Point 2) :
    weightedWindow h η c p j w =
      speed c p j (fun a => (w a : ℂ)) * Current.window h η w := by
  change weightedWindow h η c p j w = speed c p j (realPoint w) * Current.window h η w
  simp only [weightedWindow,sum_apply,smul_apply,smul_eq_mul,
    speed,Polynomial.basis_add,Polynomial.basis_real,Finset.sum_mul,mul_assoc,window,
    Contract.weight_apply (Contract.realBasis_temperate _),Contract.realBasis]

def orderedReading (b : Bool) (z : Position n) (j : Fin 3) : ℂ :=
  point (relative (Separation.branch W l (τ 0 j) i b) b i (weightedWindow h η c p j)) z

theorem orderedReading_eq (b : Bool) (z : Position n) (j : Fin 3) :
    orderedReading W τ l i h η c p b z j =
      ∑ k, c k * ∑ r, Polynomial.coeff k r p * reading W τ l i h η r j b z := by
  simp only [orderedReading,reading,point,weightedWindow,map_sum,map_smul,
    sum_apply,smul_apply,smul_eq_mul]

theorem scalar_sum (z : Position n) :
    (∑ k, c k * scalar W τ l i h η k z p) =
      Complex.I * ((∑ j, orderedReading W τ l i h η c p false z j) -
        ∑ j, orderedReading W τ l i h η c p true z j) := by
  simp only [orderedReading_eq,scalar,← Finset.sum_sub_distrib]
  simp_rw [mul_left_comm (c _) Complex.I, ← Finset.mul_sum]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_sub,Finset.sum_sub_distrib]

end StressTensor.IsingIII.WardCharge.Observable.Local.Insertion
end

module

public import StressTensor.IsingIII.TTT.Wick.Full
public import StressTensor.IsingIII.TTT.Wick.LineEdge

/-! The public Pauli edge differentiates the scalar propagator first.
The local spinor derivative convention agrees even as an equality of
functions, before any further endpoint derivatives are taken. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick

theorem edge_gradient (x y : Point 2) (i : Index) :
    edge scalarProp x y [i] [] = propagator [i] x y := by
  have hf : (fun u => scalarProp u y) = (4 * Real.pi)⁻¹ • (fun u => green (u + -y)) := by
    funext u
    simp only [scalarProp, sub_eq_add_neg, green, Pi.smul_apply, smul_eq_mul,
      one_div, mul_inv]
  change fderiv ℝ (fun u => scalarProp u y) x (Pi.single i 1) = _
  rw [hf, fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul, fderiv_comp_add_right,
    propagator, jet, jet, diff, sub_eq_add_neg, div_eq_mul_inv, mul_comm]

theorem spinEdge_eq (x y : Point 2) (l r : Word) :
    spinEdge x y l r =
      gamma (fun i => endpoint l r (fun a b => -propagator [i] a b) x y) := by
  simp only [spinEdge, edge_gradient]
  simp only [edge_eq, slash_eq]

theorem spinVector_edge (x y : Point 2) (i : Index) (m : Bool) (j : Index) (n : Bool) :
    gamma (spinVector x y i m j n) =
      (if n then (1 : ℂ) else -1) • spinEdge x y (fermionOut i m) (fermionIn j n) := by
  let v : Point 2 := fun r => endpoint (fermionOut i m) (fermionIn j n)
    (fun a b => -propagator [r] a b) x y
  have hv : spinVector x y i m j n = (if n then (1 : ℝ) else -1) • v := rfl
  rw [hv, gamma_smul, spinEdge_eq]
  cases n <;> simp only [Bool.false_eq_true, ite_false, ite_true, Complex.ofReal_neg,
    Complex.ofReal_one, v]

end StressTensor.IsingIII.TTT.Wick
end

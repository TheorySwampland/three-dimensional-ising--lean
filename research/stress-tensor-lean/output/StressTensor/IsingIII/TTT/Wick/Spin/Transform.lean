module

public import StressTensor.IsingIII.TTT.Wick.Spin.Cycle
public import StressTensor.IsingIII.TTT.Wick.Spin.Vertex
public import StressTensor.IsingIII.TTT.Wick.Trace

/-! Cyclic invariance of the real part of the double trace.
Both triangle orientations retain their order of Pauli multiplication. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick.Spin

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick
open UniqueCFT Filter
open scoped Topology

theorem read_cyclic (X Y : Blocks) : readTrace (X * Y) = readTrace (Y * X) := by
  unfold readTrace
  apply congrArg Complex.re
  change (∑ i, (X * Y) i i).trace = (∑ j, (Y * X) j j).trace
  simp only [Matrix.mul_apply (n := Port), Matrix.trace_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact Matrix.trace_mul_comm _ _

theorem read_smul (c : ℝ) (X : Blocks) : readTrace ((c : ℂ) • X) = c * readTrace X := by
  simp only [readTrace, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

theorem pair_transform {x y x' y' : Point 2} {D E : Frame} {a b c : ℝ}
    (hD : Regular D a) (hE : Regular E b)
    (h : line x' y' = (c : ℂ) • pull D E (line x y))
    (k : line y' x' = (c : ℂ) • pull E D (line y x)) (A B : Tensor) :
    majoranaPair x' y' (transform D.Q A) (transform E.Q B) =
      c ^ 2 * (a * D.scale) * (b * E.scale) * majoranaPair x y A B := by
  rw [pair_trace, pair_trace, h, k]
  simp only [pull, Matrix.mul_smul, Matrix.smul_mul, read_smul]
  rw [cycle_pair readTrace read_cyclic, vertex_act hD, vertex_act hE]
  simp only [Matrix.mul_smul, Matrix.smul_mul, read_smul]
  ring

theorem oriented_transform {x y z x' y' z' : Point 2} {D E F : Frame} {a b d c : ℝ}
    (hD : Regular D a) (hE : Regular E b) (hF : Regular F d)
    (h : line x' y' = (c : ℂ) • pull D E (line x y))
    (k : line y' z' = (c : ℂ) • pull E F (line y z))
    (l : line z' x' = (c : ℂ) • pull F D (line z x)) (A B C : Tensor) :
    orientedTriple x' y' z' (transform D.Q A) (transform E.Q B) (transform F.Q C) =
      c ^ 3 * (a * D.scale) * (b * E.scale) * (d * F.scale) * orientedTriple x y z A B C := by
  rw [oriented_trace, oriented_trace, h, k, l]
  simp only [pull, Matrix.mul_smul, Matrix.smul_mul, read_smul]
  rw [cycle_triangle readTrace read_cyclic, vertex_act hD, vertex_act hE, vertex_act hF]
  simp only [Matrix.mul_smul, Matrix.smul_mul, read_smul]
  ring

theorem triple_transform {x y z x' y' z' : Point 2} {D E F : Frame} {a b d c : ℝ}
    (hD : Regular D a) (hE : Regular E b) (hF : Regular F d)
    (h₁ : line x' y' = (c : ℂ) • pull D E (line x y))
    (h₂ : line y' z' = (c : ℂ) • pull E F (line y z))
    (h₃ : line z' x' = (c : ℂ) • pull F D (line z x))
    (k₁ : line x' z' = (c : ℂ) • pull D F (line x z))
    (k₂ : line z' y' = (c : ℂ) • pull F E (line z y))
    (k₃ : line y' x' = (c : ℂ) • pull E D (line y x)) (A B C : Tensor) :
    majoranaTriple x' y' z' (transform D.Q A) (transform E.Q B) (transform F.Q C) =
      c ^ 3 * (a * D.scale) * (b * E.scale) * (d * F.scale) * majoranaTriple x y z A B C := by
  rw [majoranaTriple, majoranaTriple, oriented_transform hD hE hF h₁ h₂ h₃,
    oriented_transform hD hF hE k₁ k₂ k₃]
  ring

end StressTensor.IsingIII.TTT.Wick.Spin
end

module

public import StressTensor.IsingIII.TTT.Wick.Spin.TangentJet
public import StressTensor.IsingIII.TTT.Wick.Spin.PathGamma

/-! Pauli matrices transport each real endpoint derivative to the
corresponding derivative port of the full spinor line. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick.Spin

open Matrix QFTInfra.Foundation Filter
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick
open scoped Topology ContDiff

variable {a : ℝ → Point 2} {v x y : Point 2}

private theorem line_gamma (x y : Point 2) (b c : Port) :
    line x y b c = gamma (components x y b c) := by
  rw [line, Matrix.of_apply, spinEdge_eq]
  rfl

private theorem gamma_weighted (v : Point 2) (F : Index → Point 2) :
    gamma (∑ i : Index, v i • F i) = ∑ i : Index, (v i : ℂ) • gamma (F i) := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three, gamma_add, gamma_add,
    gamma_smul, gamma_smul, gamma_smul]

/-- An arbitrary departure velocity is contracted against the three
outgoing derivative ports, leaving the arrival port unchanged. -/
theorem slope_left (h : x ≠ y) (ha : a 0 = x) (hv : HasDerivAt a v 0) (b : Port) :
    Slope (fun t => line (a t) y none b) (∑ i : Index, (v i : ℂ) • line x y (some i) b) := by
  have hd := gamma_slope (components_left h ha hv b)
  rw [gamma_weighted] at hd
  simp only [line_gamma]
  exact hd

/-- The derivative at the arrival end acts on the second port. Its
displacement sign is already part of the differentiated edge. -/
theorem slope_right (h : x ≠ y) (ha : a 0 = y) (hv : HasDerivAt a v 0) (b : Port) :
    Slope (fun t => line x (a t) b none) (∑ i : Index, (v i : ℂ) • line x y b (some i)) := by
  have hd := gamma_slope (components_right h ha hv b)
  rw [gamma_weighted] at hd
  simp only [line_gamma]
  exact hd

end StressTensor.IsingIII.TTT.Wick.Spin
end

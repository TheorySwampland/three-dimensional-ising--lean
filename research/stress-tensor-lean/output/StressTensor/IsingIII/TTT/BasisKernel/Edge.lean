module

public import StressTensor.IsingIII.TTT.BasisKernel.Basic

/-! The reflection in the inverted displacement is the ordered product
of the three edge reflections. This identifies the longitudinal frame
without choosing a sign for its axis. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.BasisKernel

open Matrix QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint
open StressTensor.Primary.Cocycle

theorem edge_rev (a b : Point 2) : inversionMatrix (a - b) = inversionMatrix (b - a) := by
  rw [← neg_sub b a, ← neg_one_smul ℝ, reflection_scale (by norm_num : (-1 : ℝ) ≠ 0)]

private theorem chart_difference {a : Point 2} (ha : a ≠ 0) (b : Point 2) :
    chart a b = sqLength a • (inversionMatrix a).mulVec (Kelvin.inv b - Kelvin.inv a) := by
  calc
    chart a b = chart a b - chart a a := by rw [chart_self ha, sub_zero]
    _ = _ := by
      rw [chart, chart, Primary.move, Primary.move, add_sub_add_right_eq_sub,
        ← smul_sub, ← mulVec_sub]

/-- Inversion rotates an edge reflection on the left and right by the
local reflection at its respective ends. -/
theorem edge_inv {a b : Point 2} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    inversionMatrix (Kelvin.inv a - Kelvin.inv b) =
      inversionMatrix a * inversionMatrix (a - b) * inversionMatrix b := by
  have he := chain_matrix ha hb hab.symm
  rw [chart_difference ha, reflection_scale (sqLength_pos ha).ne',
    reflection_rotate (reflection_orthogonal ha), edge_rev (Kelvin.inv b) (Kelvin.inv a),
    edge_rev b a] at he
  rw [← he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, reflection_sq ha, one_mul,
    Matrix.mul_assoc, reflection_sq hb, Matrix.mul_one]

theorem loop_eq {u x y : Point 2} (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y) :
    loop u x y = inversionMatrix (displacement u x y) := by
  rw [displacement, edge_inv (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr huy)
    (sub_left_inj.not.mpr hux.symm), sub_sub_sub_cancel_right, loop]

end StressTensor.IsingIII.TTT.BasisKernel
end

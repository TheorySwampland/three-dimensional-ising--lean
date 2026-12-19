module

public import StressTensor.IsingIII.TTT.Ward.TraceBasis

/-! The Ward trace is independent of the unit direction. In the adapted
frame each coordinate of the two equal polarizations contributes its
squared norm, with a sign reversal in the vector sector. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Ward

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

private theorem contract_coordinate (P : Polar) (B : Tensor) :
    contract P.tensor B = 3 / 2 * P.a * (polar B).a + 2 * P.dot (polar B) + P.pair (polar B) := by
  norm_num [contract, Polar.tensor, polar, Matrix.trace, Fin.sum_univ_three, Polar.dot, Polar.pair]
  ring

/-- Dual tests for the five entries of `polar B`. -/
private def aTest : Polar := ⟨2 / 3, 0, 0, 0, 0⟩
private def xTest : Polar := ⟨0, 1 / 2, 0, 0, 0⟩
private def yTest : Polar := ⟨0, 0, 1 / 2, 0, 0⟩
private def pTest : Polar := ⟨0, 0, 0, 1 / 2, 0⟩
private def qTest : Polar := ⟨0, 0, 0, 0, 1 / 2⟩

private theorem diagonal_form (α β γ δ : ℝ) (B : Tensor) :
    form α β γ δ (polar (vecMulVec pole pole)) (polar B) (polar B).flip =
      (2 / 3 : ℝ) * (α * (contract aTest.tensor B) ^ 2 -
        β * ((contract xTest.tensor B) ^ 2 + (contract yTest.tensor B) ^ 2) +
        2 * γ * ((contract pTest.tensor B) ^ 2 + (contract qTest.tensor B) ^ 2)) := by
  have he : polar (vecMulVec pole pole) = aTest := by
    norm_num [polar, pole, vecMulVec_apply, Pi.single_apply, Matrix.trace, Fin.sum_univ_three, aTest]
  simp only [he, contract_coordinate]
  generalize polar B = P
  norm_num [form, aTest, xTest, yTest, pTest, qTest, Polar.dot, Polar.pair, Polar.sandwich,
    Polar.flip]
  ring

/-- Summing the diagonal angular kernel before integration removes all
directional dependence. -/
theorem angular_trace {K : Kernel} (h : IsAdmissible K) {n : Point 2} (hn : radius n = 1) :
    (∑ i : Fin 3, ∑ j : Fin 3, angular K n (vecMulVec n n) (unitTest i j) (unitTest i j)) =
      4 / 9 * (alpha K + 15 * gamma K) := by
  have hn' : n ≠ 0 := by
    intro he
    norm_num [he, radius] at hn
  obtain ⟨Q, hQ, hd⟩ := UniqueCFT.exists_orthogonal_direction pole_radius hn'
  rw [hn, one_smul] at hd
  have he : transform Q.transpose (vecMulVec n n) = vecMulVec pole pole := by
    rw [← hd, ← transform_dyad, transform_cancel hQ]
  have hu (i j : Fin 3) := angular_formula h hQ hd (vecMulVec n n) (unitTest i j) (unitTest i j)
  simp only [he] at hu
  have hu' (i j : Fin 3) := (hu i j).trans (diagonal_form _ _ _ _ _)
  simp only [hu', beta_eq h, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, projected_trace hQ, Polar.contract_tensor]
  norm_num [aTest, xTest, yTest, pTest, qTest, Polar.dot, Polar.pair]
  ring

end StressTensor.IsingIII.TTT.Ward
end

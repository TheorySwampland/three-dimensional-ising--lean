module

public import StressTensor.IsingIII.Fluctuation.CoeffStencil

/-! Contraction against a symmetric matrix. The trace subtraction can be
moved onto the test matrix before applying the mixed difference, and the two
orders of the selected off-diagonal entry give equal contributions. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Fluctuation

open QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

namespace Coeff

private theorem expansion (ℓ : ℝ × ℝ) (σ : SpinConfiguration) (z : Site) (A : Tensor) :
    contract (latticeTensor ℓ σ z) A =
      (∑ k, -bond σ z k / ℓ.1 * (A k k - A.trace / 3)) +
      ∑ k, ∑ l, -faceAverage σ z k l / ℓ.2 * (if k = l then 0 else A k l) := by
  simp [contract, latticeTensor, Matrix.trace, Fin.sum_univ_three]
  ring

private theorem double_count (A : Tensor) (hA : A.IsSymm) (i j : Fin 3) (hij : i ≠ j)
    (b c : ℝ) :
    (∑ k, ∑ l, -(if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then b else 0) / c *
      (if k = l then 0 else A k l)) = 2 * (-b / c * A i j) := by
  have term (k l : Fin 3) :
      -(if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then b else 0) / c *
        (if k = l then 0 else A k l) =
      (if k = i ∧ l = j then -b / c * A i j else 0) +
      (if k = j ∧ l = i then -b / c * A i j else 0) := by
    by_cases hp : k = i ∧ l = j
    · obtain ⟨rfl, rfl⟩ := hp
      simp [hij]
    by_cases hq : k = j ∧ l = i
    · obtain ⟨rfl, rfl⟩ := hq
      simp [Ne.symm hij, hA.apply l k]
    simp [hp, hq]
  simp only [term, Finset.sum_add_distrib, ite_and, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, two_mul]

variable (ℓ : ℝ × ℝ) (A : Tensor) (x z : Site) (i j : Fin 3) (σ : SpinConfiguration)

/-- The two endpoints carry exactly the diagonal, traceless polarization. -/
theorem contract_axis :
    mixed (fun τ => contract (latticeTensor ℓ τ z) A) x (x + Pi.single i 1) σ =
      (-2 / ℓ.1 * spinValue σ x * spinValue σ (x + Pi.single i 1)) *
        ((hit z x + hit z (x + Pi.single i 1)) * (A i i - A.trace / 3)) := by
  simp only [expansion, mixed_add, mixed_sum, mixed_weight, bond_axis, average_axis,
    neg_ite, ite_div, ite_mul, neg_zero, zero_div, zero_mul, Finset.sum_const_zero,
    add_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- Both matrix orders contribute at each of the four corners. -/
theorem contract_face (hA : A.IsSymm) (hij : i ≠ j) :
    mixed (fun τ => contract (latticeTensor ℓ τ z) A) x
      (x + Pi.single i 1 + Pi.single j 1) σ =
      (-2 / ℓ.2 * spinValue σ x * spinValue σ (x + Pi.single i 1 + Pi.single j 1)) *
        (corners z x i j * A i j) := by
  simp only [expansion, mixed_add, mixed_sum, mixed_weight, bond_face, average_face,
    neg_zero, zero_div, zero_mul, Finset.sum_const_zero, zero_add]
  rw [double_count A hA i j hij]
  ring

end Coeff

end StressTensor.IsingIII.Fluctuation
end

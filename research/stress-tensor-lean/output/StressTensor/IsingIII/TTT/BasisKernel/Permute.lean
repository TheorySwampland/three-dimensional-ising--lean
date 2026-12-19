module

public import StressTensor.IsingIII.TTT.BasisKernel.EdgeAction
public import StressTensor.IsingIII.TTT.BasisKernel.Algebra

/-! Simultaneous relabeling of the three positions and polarizations
preserves the explicit stress kernel. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.BasisKernel

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

variable {u x y : Point 2}

theorem value_swap₁₂ (p q : ℝ) (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y)
    (A B C : Tensor) : value p q x u y B A C = value p q u x y A B C := by
  have hw : weight x u y = weight u x y := by
    rw [weight, weight, radius_rev x u]
    ring
  rw [value, value, hw, loop_swap₁₂ hux huy hxy, shape_swap₁₂]

theorem value_swap₁₃ (p q : ℝ) (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y)
    (A B C : Tensor) : value p q y x u C B A = value p q u x y A B C := by
  have hw : weight y x u = weight u x y := by
    rw [weight, weight, radius_rev y x, radius_rev y u, radius_rev x u]
    ring
  obtain ⟨Q, hQ, hR, hA, hB, hC⟩ := swap_outer_frame hux huy hxy
  have he := shape_equiv p q hQ (loop u x y) (transform (inversionMatrix (u - y)) A)
    (transform (inversionMatrix (x - y)) B) (transform (loop u x y) C)
  rw [hR, transform_comp, transform_comp, transform_comp, hA, hB, hC] at he
  rw [value, value, hw, shape_swap₁₃, he]

theorem value_swap₂₃ (p q : ℝ) (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y)
    (A B C : Tensor) : value p q u y x A C B = value p q u x y A B C := by
  rw [value_swap₁₂ p q huy.symm hxy.symm hux, value_swap₁₃ p q hux.symm hxy huy,
    value_swap₁₂ p q hux huy hxy]

theorem value_permute (p q : ℝ) (x : Config 2 3) (hx : Function.Injective x)
    (A : Fin 3 → Tensor) (σ : Equiv.Perm (Fin 3)) :
    value p q (x (σ 0)) (x (σ 1)) (x (σ 2)) (A (σ 0)) (A (σ 1)) (A (σ 2)) =
      value p q (x 0) (x 1) (x 2) (A 0) (A 1) (A 2) := by
  have h₁ := hx.ne (by decide : (0 : Fin 3) ≠ 1)
  have h₂ := hx.ne (by decide : (0 : Fin 3) ≠ 2)
  have h₃ := hx.ne (by decide : (1 : Fin 3) ≠ 2)
  suffices ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      value p q (x i) (x j) (x k) (A i) (A j) (A k) =
        value p q (x 0) (x 1) (x 2) (A 0) (A 1) (A 2) from
    this _ _ _ (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide))
  intro i j k hij hik hjk
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    try first | exact (hij rfl).elim | exact (hik rfl).elim | exact (hjk rfl).elim
  · rfl
  · exact value_swap₂₃ p q h₁ h₂ h₃ _ _ _
  · exact value_swap₁₂ p q h₁ h₂ h₃ _ _ _
  · exact (value_swap₁₂ p q h₃.symm h₂.symm h₁.symm _ _ _).trans
      (value_swap₁₃ p q h₁ h₂ h₃ _ _ _)
  · exact (value_swap₁₃ p q h₁.symm h₃ h₂ _ _ _).trans
      (value_swap₁₂ p q h₁ h₂ h₃ _ _ _)
  · exact value_swap₁₃ p q h₁ h₂ h₃ _ _ _

end StressTensor.IsingIII.TTT.BasisKernel
end

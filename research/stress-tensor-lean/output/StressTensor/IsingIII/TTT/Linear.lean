module

public import StressTensor.IsingIII.TTT.Symmetry

/-! Linearity in each polarization and reduction of arbitrary matrix
tests to their five symmetric trace-free components. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

variable {K : Kernel}

theorem update_first {E : Type*} (a b c d : E) :
    Function.update ![a, b, c] 0 d = ![d, b, c] := by
  funext i
  fin_cases i <;> simp

theorem update_middle {E : Type*} (a b c d : E) :
    Function.update ![a, b, c] 1 d = ![a, d, c] := by
  funext i
  fin_cases i <;> simp

/-- The first slot as a linear functional, with the physical normalization. -/
def slot (K : Kernel) (B C : Tensor) : Tensor →ₗ[ℝ] ℝ :=
  (8 * (4 * Real.pi) ^ 3) • (K ![-pole, 0, pole]).toLinearMap ![0, B, C] 0

theorem slot_apply (K : Kernel) (A B C : Tensor) : slot K B C A = axial K A B C := by
  rw [slot, LinearMap.smul_apply, MultilinearMap.toLinearMap_apply, update_first, smul_eq_mul]
  rfl

theorem axial_add₁ (K : Kernel) (A D B C : Tensor) :
    axial K (A + D) B C = axial K A B C + axial K D B C := by
  rw [← slot_apply, map_add, slot_apply, slot_apply]

theorem axial_smul₁ (K : Kernel) (r : ℝ) (A B C : Tensor) :
    axial K (r • A) B C = r * axial K A B C := by
  rw [← slot_apply, map_smul, smul_eq_mul, slot_apply]

theorem axial_neg₁ (K : Kernel) (A B C : Tensor) : axial K (-A) B C = -axial K A B C := by
  rw [← slot_apply, map_neg, slot_apply]

theorem axial_add₂ (h : IsAdmissible K) (A B D C : Tensor) :
    axial K A (B + D) C = axial K A B C + axial K A D C := by
  rw [axial_swap₁₂ h, axial_add₁, axial_swap₁₂ h A B, axial_swap₁₂ h A D]

theorem axial_smul₂ (h : IsAdmissible K) (r : ℝ) (A B C : Tensor) :
    axial K A (r • B) C = r * axial K A B C := by
  rw [axial_swap₁₂ h, axial_smul₁, axial_swap₁₂ h]

theorem axial_neg₂ (h : IsAdmissible K) (A B C : Tensor) : axial K A (-B) C = -axial K A B C := by
  rw [axial_swap₁₂ h, axial_neg₁, axial_swap₁₂ h]

theorem axial_add₃ (h : IsAdmissible K) (A B C D : Tensor) :
    axial K A B (C + D) = axial K A B C + axial K A B D := by
  rw [axial_swap₁₃ h, axial_add₁, axial_swap₁₃ h A B C, axial_swap₁₃ h A B D]

theorem axial_smul₃ (h : IsAdmissible K) (r : ℝ) (A B C : Tensor) :
    axial K A B (r • C) = r * axial K A B C := by
  rw [axial_swap₁₃ h, axial_smul₁, axial_swap₁₃ h]

theorem axial_neg₃ (h : IsAdmissible K) (A B C : Tensor) : axial K A B (-C) = -axial K A B C := by
  rw [axial_swap₁₃ h, axial_neg₁, axial_swap₁₃ h]

theorem axial_project₁ (h : IsAdmissible K) (A B C : Tensor) :
    axial K (polar A).tensor B C = axial K A B C := by
  have hs := h.symmetricTraceless _ pole_triple ![A, B, C] 0
  rw [update_first, update_first, cons_val_zero] at hs
  have ht : axial K A.transpose B C = axial K A B C :=
    congrArg (8 * (4 * Real.pi) ^ 3 * ·) hs.1
  have hz : axial K 1 B C = 0 := by
    rw [← reduced_pole, reduced, hs.2, mul_zero]
  rw [tensor_polar, ← slot_apply, map_sub, map_smul, map_smul, map_add]
  simp only [smul_eq_mul, slot_apply, ht, hz]
  ring

theorem axial_project (h : IsAdmissible K) (A B C : Tensor) :
    axial K (polar A).tensor (polar B).tensor (polar C).tensor = axial K A B C := by
  rw [axial_project₁ h, axial_swap₁₂ h, axial_project₁ h, axial_swap₁₂ h, axial_swap₁₃ h,
    axial_project₁ h, axial_swap₁₃ h]

end StressTensor.IsingIII.TTT
end

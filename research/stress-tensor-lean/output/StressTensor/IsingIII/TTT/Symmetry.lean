module

public import StressTensor.IsingIII.TTT.Transport

/-! Permutation of the three slots in the axial frame. In inverted
coordinates the first two insertions are interchangeable by a translation
and central reflection. The end points exchange directly by reflection. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

open UniqueCFT
variable {K : Kernel}

private theorem swap_first {E : Type*} (x y z : E) :
    ![x, y, z] ∘ Equiv.swap 0 1 = ![y, x, z] := by
  funext i
  fin_cases i <;> norm_num [Equiv.swap_apply_def]

private theorem swap_outer {E : Type*} (x y z : E) :
    ![x, y, z] ∘ Equiv.swap 0 2 = ![z, y, x] := by
  funext i
  fin_cases i <;> norm_num [Equiv.swap_apply_def]

private theorem pair_permute (h : IsAdmissible K) {v w : Point 2}
    (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v ≠ w) (A B C : Tensor) :
    pair K w v B A C = pair K v w A B C := by
  have he := h.permute _ (injective_triple (Kelvin.inv_bijective.1.ne hvw) (inv_ne hv)
    (inv_ne hw)) ![transform (inversionMatrix v) A, transform (inversionMatrix w) B, C]
    (Equiv.swap 0 1)
  rw [swap_first, swap_first] at he
  rw [pair, pair, reduced, reduced, he, weight, weight, radius_rev (Kelvin.inv w) (Kelvin.inv v)]
  ring

theorem axial_swap₁₂ (h : IsAdmissible K) (A B C : Tensor) :
    axial K B A C = axial K A B C := by
  have hd : (1 : ℝ) • (-1 : Tensor).mulVec pole = pole - (2 : ℝ) • pole := by
    rw [one_smul, neg_mulVec, one_mulVec, two_smul]
    abel
  have he := pair_permute h pole_ne pole_twice pole_distinct A B (transform (inversionMatrix pole) C)
  rw [pair_frame h pole_twice pole_ne pole_distinct.symm (by simp) zero_lt_one hd,
    axis_pair h, transpose_neg, transpose_one, transform_neg, transform_neg, transform_neg,
    transform_id, transform_id, transform_id, reflection_transform pole_ne] at he
  exact he

theorem axial_swap₁₃ (h : IsAdmissible K) (A B C : Tensor) :
    axial K C B A = axial K A B C := by
  have he := h.permute _ pole_triple ![A, B, C] (Equiv.swap 0 2)
  rw [swap_outer, swap_outer] at he
  have hs := h.similarity _ pole_triple ![C, B, A] (-1) 0 1 (by simp) zero_lt_one
  rw [triple_map (fun z => (1 : ℝ) • (-1 : Tensor).mulVec z + 0), triple_map (transform (-1))] at hs
  simp only [neg_mulVec, one_mulVec, neg_neg, neg_zero, one_smul, add_zero, transform_neg,
    transform_id, Real.one_rpow, one_mul] at hs
  exact congrArg (8 * (4 * Real.pi) ^ 3 * ·) (hs.symm.trans he)

theorem axial_swap₂₃ (h : IsAdmissible K) (A B C : Tensor) :
    axial K A C B = axial K A B C := by
  rw [axial_swap₁₂ h C A B, axial_swap₁₃ h B A C, axial_swap₁₂ h]

end StressTensor.IsingIII.TTT
end

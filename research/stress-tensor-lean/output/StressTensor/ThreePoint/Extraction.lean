module

public import StressTensor.ThreePoint.Main

/-! The coefficient selected by the axial reading is intrinsic. This
separates the geometric part of the three-point law from its Ward charge. -/

@[expose] public section
noncomputable section
namespace StressTensor.ThreePoint

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint

variable {Δ c d : ℝ} {K : MixedKernel}

private theorem reference_projection :
    threePointTensor 0 (UniqueCFT.Kelvin.inv (axis + axis)) (UniqueCFT.Kelvin.inv axis) =
      axisTensor := by
  change
    let V := UniqueCFT.Kelvin.inv (UniqueCFT.Kelvin.inv (axis + axis) - 0) -
      UniqueCFT.Kelvin.inv (UniqueCFT.Kelvin.inv axis - 0)
    (radius V ^ 2)⁻¹ • vecMulVec V V - (1 / 3 : ℝ) • (1 : Tensor) = axisTensor
  simp only [sub_zero, UniqueCFT.Kelvin.inv_inv, add_sub_cancel_right, axis_radius, one_pow,
    inv_one, one_smul, axisTensor]

/-- Evaluation on the reference polarization recovers the scalar in any
three-point formula, without requiring a priori covariance. -/
theorem HasThreePoint.extract (h : HasThreePoint Δ K c) : coefficient Δ K = c := by
  let p := UniqueCFT.Kelvin.inv (axis + axis)
  let q := UniqueCFT.Kelvin.inv axis
  let E : Tensor := diagonal ![2, -1, -1]
  have hx : (0 : Point 2) ≠ p := Ne.symm (mt UniqueCFT.Kelvin.inv_eq_zero.mp (double_ne axis_ne))
  have hy : (0 : Point 2) ≠ q := Ne.symm (mt UniqueCFT.Kelvin.inv_eq_zero.mp axis_ne)
  have hxy : p ≠ q := UniqueCFT.Kelvin.inv_bijective.1.ne (double_distinct axis_ne)
  have hc : contract E (threePointTensor 0 p q) = 2 := by
    rw [show threePointTensor 0 p q = axisTensor from reference_projection, axis_contract]
    norm_num [E, Matrix.trace, Fin.sum_univ_three]
  have hw := (weight_pos Δ hx hy hxy).ne'
  change K 1 2 ![0] ![p, q] ![E] / weight Δ 0 p q / 2 = c
  rw [h _ _ _ hx hy hxy E, hc]
  change c * weight Δ 0 p q * 2 / weight Δ 0 p q / 2 = c
  field_simp

theorem HasThreePoint.unique (hc : HasThreePoint Δ K c) (hd : HasThreePoint Δ K d) : c = d :=
  hc.extract.symm.trans hd.extract

theorem normalized_iff_eq (hP : IsPrimary Δ K) (hS : IsSymmetricTraceless K) :
    HasMagneticThreePoint Δ K ↔ coefficient Δ K = -(3 * Δ) / (8 * Real.pi) := by
  rw [normalized_iff]
  exact ⟨HasThreePoint.extract, fun h => h ▸ three_point hP hS⟩

end StressTensor.ThreePoint
end

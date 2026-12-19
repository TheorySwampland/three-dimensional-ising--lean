module

public import StressTensor.IsingIII.TTT.Chart

/-! A normalized axial reading is the value in a fixed finite chart.
The third polarization is reflected in the chart convention. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

open UniqueCFT
open StressTensor.ThreePoint (scaled_radius)

variable {K : Kernel} {Q : Tensor}

theorem pole_opposite : -pole ≠ pole := neg_ne_self.mpr pole_ne

theorem pole_triple : Function.Injective ![-pole, 0, pole] :=
  injective_triple (neg_ne_zero.mpr pole_ne) pole_opposite pole_ne.symm

theorem pole_twice : (2 : ℝ) • pole ≠ 0 := smul_ne_zero two_ne_zero pole_ne

theorem pole_distinct : pole ≠ (2 : ℝ) • pole := by
  rw [two_smul]
  exact fun h => pole_ne (add_left_cancel ((add_zero pole).trans h)).symm

theorem weight_pole : weight (-pole) 0 pole = 8 * (4 * Real.pi) ^ 3 := by
  rw [weight, radius_rev (-pole) 0, radius_rev (-pole) pole, radius_rev 0 pole,
    sub_zero, sub_neg_eq_add, zero_add, sub_neg_eq_add, ← two_smul ℝ pole,
    scaled_radius (by norm_num : (0 : ℝ) < 2), pole_radius]
  ring

theorem reduced_pole (K : Kernel) (A B C : Tensor) :
    reduced K (-pole) 0 pole A B C = axial K A B C := by
  rw [reduced, weight_pole]
  rfl

theorem transform_neg (Q A : Tensor) : transform (-Q) A = transform Q A := by
  simp [transform]

theorem axial_stabilizer (h : IsAdmissible K) (hQ : Q.transpose * Q = 1)
    (hn : Q.mulVec pole = pole) (A B C : Tensor) :
    axial K (transform Q A) (transform Q B) (transform Q C) = axial K A B C := by
  have he := reduced_similarity h (neg_ne_zero.mpr pole_ne) pole_opposite pole_ne.symm
    hQ zero_lt_one 0 A B C
  simpa only [one_smul, add_zero, mulVec_neg, mulVec_zero, hn, reduced_pole] using he

theorem axial_reflection (h : IsAdmissible K) (A B C : Tensor) :
    axial K (transform (inversionMatrix pole) A) (transform (inversionMatrix pole) B)
      (transform (inversionMatrix pole) C) = axial K A B C := by
  have hQ : (-(inversionMatrix pole)).transpose * (-(inversionMatrix pole)) = 1 := by
    rw [transpose_neg, neg_mul_neg, reflection_orthogonal pole_ne]
  have hn : (-(inversionMatrix pole)).mulVec pole = pole := by
    rw [neg_mulVec, reflection_apply, ← radius_sq_eq_dotProduct, pole_radius]
    norm_num
    module
  simpa only [transform_neg] using axial_stabilizer h hQ hn A B C

theorem axis_pair (h : IsAdmissible K) (A B C : Tensor) :
    pair K pole ((2 : ℝ) • pole) A B C =
      axial K A B (transform (inversionMatrix pole) C) := by
  have hi : Kelvin.inv pole = pole := by simp [Kelvin.inv, pole_radius]
  have hj : Kelvin.inv ((2 : ℝ) • pole) = (1 / 2 : ℝ) • pole := by
    rw [Kelvin.inv, scaled_radius (by norm_num : (0 : ℝ) < 2), pole_radius, smul_smul]
    norm_num
  have he := reduced_similarity h (Kelvin.inv_bijective.1.ne pole_distinct)
    (inv_ne pole_ne) (inv_ne pole_twice) (Q := -1) (by simp) (by norm_num : (0 : ℝ) < 2)
    pole (transform (inversionMatrix pole) A) (transform (inversionMatrix ((2 : ℝ) • pole)) B) C
  rw [pair, ← he, hi, hj, neg_mulVec, neg_mulVec, mulVec_zero, one_mulVec, one_mulVec,
    smul_zero, zero_add, smul_neg, smul_neg, smul_smul,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, neg_add_cancel,
    show -((2 : ℝ) • pole) + pole = -pole by rw [two_smul]; abel,
    transform_neg, transform_neg, transform_neg, transform_id, transform_id, transform_id,
    reflection_scale two_ne_zero, reduced_pole, ← axial_reflection h A B (transform _ C),
    reflection_transform pole_ne]

end StressTensor.IsingIII.TTT
end

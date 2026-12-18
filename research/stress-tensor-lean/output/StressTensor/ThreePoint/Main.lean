module

public import StressTensor.ThreePoint.Transport
import StressTensor.TwoPoint.Average
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! A normalized three-point functional is fixed by one number. The
stabilizer of the reference displacement removes all transverse anisotropy,
and the trace condition determines the scalar subtraction on arbitrary
matrix polarizations. -/

@[expose] public section
noncomputable section
namespace StressTensor.ThreePoint

open Matrix QFTInfra.Foundation
open UniqueCFT (exists_orthogonal_direction radius_pos_of_ne)
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint

variable {Δ : ℝ} {K : MixedKernel} {w : Point 2}

def axisTensor : Tensor := vecMulVec axis axis - (1 / 3 : ℝ) • (1 : Tensor)

theorem axis_contract (A : Tensor) : contract A axisTensor = A 0 0 - A.trace / 3 := by
  norm_num [axisTensor, contract, axis, Matrix.trace, vecMulVec_apply, Matrix.one_apply,
    Fin.sum_univ_three]
  ring

private def functional (Δ : ℝ) (K : MixedKernel) : Tensor →ₗ[ℝ] ℝ :=
  let p := UniqueCFT.Kelvin.inv (axis + axis)
  let q := UniqueCFT.Kelvin.inv axis
  (weight Δ 0 p q)⁻¹ • (K 1 2 ![0] ![p, q]).toLinearMap 0 0

private theorem functional_apply (Δ : ℝ) (K : MixedKernel) (A : Tensor) :
    functional Δ K A = along Δ K axis A := by
  have h : Function.update (0 : Fin 1 → Tensor) 0 A = ![A] := by
    funext i
    fin_cases i
    simp
  simp only [functional, LinearMap.smul_apply, MultilinearMap.toLinearMap_apply, h,
    smul_eq_mul, along, reduced, div_eq_mul_inv, mul_comm]

private theorem functional_one (Δ : ℝ) (hS : IsSymmetricTraceless K) :
    functional Δ K 1 = 0 := by
  have h := (hS 1 2 _ _ (along_separated axis_ne) 0 0).2
  have he : Function.update (0 : Fin 1 → Tensor) 0 1 = ![1] := by
    funext i
    fin_cases i
    simp
  rw [he] at h
  rw [functional_apply, along, reduced, h, zero_div]

/-- A canonical coefficient in the challenge normalization of tensor contraction. -/
def coefficient (Δ : ℝ) (K : MixedKernel) : ℝ :=
  along Δ K axis (diagonal ![2, -1, -1]) / 2

theorem axis_formula (hP : IsPrimary Δ K) (hS : IsSymmetricTraceless K) (A : Tensor) :
    along Δ K axis A = coefficient Δ K * contract A axisTensor := by
  have hi (Q : Tensor) (hQ : Q.transpose * Q = 1) (h : Q.mulVec axis = axis) (B : Tensor) :
      functional Δ K (transform Q B) = functional Δ K B := by
    rw [functional_apply, functional_apply]
    simpa only [h, one_smul] using along_similarity hP axis_ne hQ zero_lt_one B
  let P := A - (A.trace / 3) • (1 : Tensor)
  have ht : P.trace = 0 := by
    rw [show P = _ from rfl, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
      smul_eq_mul, Fintype.card_fin]
    norm_num
  have h := axis_evaluation (functional Δ K) (map_add _) (fun c B => map_smul _ c B) hi P ht
  rw [coefficient, ← functional_apply, ← functional_apply, axis_contract]
  simpa only [P, map_sub, map_smul, functional_one Δ hS, mul_zero, sub_zero,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one] using h

private theorem rotate_axis_tensor {Q : Tensor} (hQ : Q.transpose * Q = 1)
    (hw : w ≠ 0) (hd : radius w • Q.mulVec axis = w) :
    transform Q axisTensor =
      (radius w ^ 2)⁻¹ • vecMulVec w w - (1 / 3 : ℝ) • (1 : Tensor) := by
  have hQQ : Q * Q.transpose = 1 := mul_eq_one_symm hQ
  have hr := (radius_pos_of_ne _ hw).ne'
  have he : Q.mulVec axis = (radius w)⁻¹ • w := by
    exact (inv_smul_smul₀ hr _).symm.trans (congrArg ((radius w)⁻¹ • ·) hd)
  have hsub (B C : Tensor) : transform Q (B - C) = transform Q B - transform Q C := by
    rw [transform, mul_sub, sub_mul, transform, transform]
  have hunit : transform Q ((1 / 3 : ℝ) • (1 : Tensor)) = (1 / 3 : ℝ) • (1 : Tensor) := by
    rw [transform, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hQQ]
  rw [axisTensor, hsub, transform_dyad, he, hunit, smul_vecMulVec, vecMulVec_smul,
    smul_smul, ← sq, inv_pow]

theorem along_formula (hP : IsPrimary Δ K) (hS : IsSymmetricTraceless K)
    (hw : w ≠ 0) (A : Tensor) :
    along Δ K w A = coefficient Δ K *
      contract A ((radius w ^ 2)⁻¹ • vecMulVec w w - (1 / 3 : ℝ) • (1 : Tensor)) := by
  obtain ⟨Q, hQ, hd⟩ := exists_orthogonal_direction axis_radius hw
  have ht : transform Q (transform Q.transpose A) = A := by
    rw [transform_comp, mul_eq_one_symm hQ, transform_id]
  have h := along_similarity hP axis_ne hQ (radius_pos_of_ne _ hw) (transform Q.transpose A)
  rw [hd, ht, axis_formula hP hS, ← contract_transform hQ, ht, rotate_axis_tensor hQ hw hd] at h
  exact h

/-- The three-point function follows from primary covariance and
tracelessness. It uses no smoothness, limiting lattice or spectral input. -/
theorem three_point (hP : IsPrimary Δ K) (hS : IsSymmetricTraceless K) :
    HasThreePoint Δ K (coefficient Δ K) := by
  intro u x y hux huy hxy A
  have hn : UniqueCFT.Kelvin.inv (x - u) - UniqueCFT.Kelvin.inv (y - u) ≠ 0 :=
    sub_ne_zero.mpr (UniqueCFT.Kelvin.inv_bijective.1.ne (fun he => hxy (sub_left_inj.mp he)))
  have h := reduce_triple hP hux huy hxy A
  rw [along_formula hP hS hn, reduced, div_eq_iff (weight_pos Δ hux huy hxy).ne',
    mul_right_comm] at h
  exact h

theorem exists_coefficient (hP : IsPrimary Δ K) (hS : IsSymmetricTraceless K) :
    ∃ c : ℝ, HasThreePoint Δ K c :=
  ⟨_, three_point hP hS⟩

end StressTensor.ThreePoint
end

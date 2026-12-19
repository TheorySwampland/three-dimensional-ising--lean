module

public import StressTensor.IsingIII.TTT.Angular
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! For every unit direction the angular chart uses the same axial
polynomial in an adapted orthogonal frame. Reflecting the last test
restores the centered finite triple with its factor eight. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

open UniqueCFT

variable {K : Kernel} {n : Point 2} {Q : Tensor}

theorem angular_frame (h : IsAdmissible K) (hQ : Q.transpose * Q = 1)
    (hd : Q.mulVec pole = n) (A B C : Tensor) :
    angular K n A B C = axial K (transform Q.transpose A) (transform Q.transpose B)
      (transform (inversionMatrix pole) (transform Q.transpose C)) := by
  have he := pair_similarity h pole_ne pole_twice pole_distinct hQ zero_lt_one
    (transform Q.transpose A) (transform Q.transpose B) (transform Q.transpose C)
  have ht (M : Tensor) : transform Q (transform Q.transpose M) = M := by
    rw [transform_comp, mul_eq_one_symm hQ, transform_id]
  rw [mulVec_smul, hd, one_smul, one_smul, ht, ht, ht, axis_pair h] at he
  exact he

theorem angular_formula (h : IsAdmissible K) (hQ : Q.transpose * Q = 1)
    (hd : Q.mulVec pole = n) (A B C : Tensor) :
    angular K n A B C = form (alpha K) (beta K) (gamma K) (delta K)
      (polar (transform Q.transpose A)) (polar (transform Q.transpose B))
      (polar (transform Q.transpose C)).flip := by
  rw [angular_frame h hQ hd, axial_formula h, polar_flip]

theorem angular_finite (h : IsAdmissible K) (hn : radius n = 1) (A B C : Tensor) :
    angular K n A B (transform (inversionMatrix n) C) =
      8 * (4 * Real.pi) ^ 3 * K ![-n, 0, n] ![A, B, C] := by
  have hn' : n ≠ 0 := by
    intro he
    norm_num [he, radius] at hn
  obtain ⟨Q, hQ, hd⟩ := exists_orthogonal_direction pole_radius hn'
  rw [hn, one_smul] at hd
  have ht (M : Tensor) : transform Q (transform Q.transpose M) = M := by
    rw [transform_comp, mul_eq_one_symm hQ, transform_id]
  have hs := h.similarity _ pole_triple
    ![transform Q.transpose A, transform Q.transpose B, transform Q.transpose C] Q 0 1 hQ zero_lt_one
  rw [triple_map (fun z => (1 : ℝ) • Q.mulVec z + 0), triple_map (transform Q), ht, ht, ht] at hs
  simp only [one_smul, add_zero, mulVec_neg, mulVec_zero, hd, Real.one_rpow, one_mul] at hs
  have hr : transform Q.transpose (transform (inversionMatrix n) C) =
      transform (inversionMatrix pole) (transform Q.transpose C) := by
    rw [← hd, ← ht C, reflection_transport hQ, transform_cancel hQ, transform_cancel hQ]
  rw [angular_frame h hQ hd, hr, reflection_transform pole_ne, hs]
  rfl

end StressTensor.IsingIII.TTT
end

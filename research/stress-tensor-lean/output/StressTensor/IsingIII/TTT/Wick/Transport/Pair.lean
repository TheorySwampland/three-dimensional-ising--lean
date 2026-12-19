module

public import StressTensor.IsingIII.TTT.Wick.Transport.Basic
import StressTensor.IsingIII.TTT.BasisKernel.Algebra
import StressTensor.IsingIII.TTT.BasisKernel.Edge

/-! A single Householder transformation followed by a dilation and a
translation suffices to transport the two-point reading. The zero normal
serves as the identity transformation. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick
open StressTensor.TwoPoint

theorem mirror_orthogonal (n : Point 2) :
    (inversionMatrix n).transpose * inversionMatrix n = 1 := by
  by_cases hn : n = 0
  · simp [hn, inversionMatrix]
  exact reflection_orthogonal hn

theorem mirror_cancel (n : Point 2) (A : Tensor) :
    transform (inversionMatrix n) (transform (inversionMatrix n) A) = A := by
  simpa only [reflection_symm] using transform_cancel (mirror_orthogonal n) A

private theorem mirror_between {u v : Point 2} (h : u ⬝ᵥ u = v ⬝ᵥ v) :
    (inversionMatrix (u - v)).mulVec u = v := by
  by_cases huv : u = v
  · simp [huv, inversionMatrix]
  have hn := pow_ne_zero 2 (radius_pos_of_ne _ (sub_ne_zero.mpr huv)).ne'
  have hd : 2 * ((u - v) ⬝ᵥ u) = radius (u - v) ^ 2 := by
    rw [radius_sq_eq_dotProduct]
    simp only [sub_dotProduct, dotProduct_sub, h, dotProduct_comm v u]
    ring
  rw [reflection_apply, div_mul_eq_mul_div, hd, div_self hn, one_smul, sub_sub_cancel]

theorem mirror_direction {v : Point 2} (hv : v ≠ 0) :
    ∃ n : Point 2, radius v • (inversionMatrix n).mulVec pole = v := by
  have hr := (radius_pos_of_ne _ hv).ne'
  have he : pole ⬝ᵥ pole = ((radius v)⁻¹ • v) ⬝ᵥ ((radius v)⁻¹ • v) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← radius_sq_eq_dotProduct, ← radius_sq_eq_dotProduct, pole_radius]
    field_simp
  exact ⟨pole - (radius v)⁻¹ • v, by rw [mirror_between he, smul_inv_smul₀ hr]⟩

theorem transport_pair {F : Two} {G : Three} (h : Covariant F G) (ha : PairAxis F)
    (x y : Point 2) (hxy : x ≠ y) (A B : Tensor) :
    F x y A B = (3 / (2 * (4 * Real.pi) ^ 2)) / radius (x - y) ^ 6 *
      contract (project A) (transform (inversionMatrix (x - y)) (project B)) := by
  have hv := sub_ne_zero.mpr hxy.symm
  have hr := radius_pos_of_ne _ hv
  obtain ⟨n, hn⟩ := mirror_direction hv
  have hQ := mirror_orthogonal n
  have he := (h.1 n hr x).1 pole_ne.symm (transform (inversionMatrix n) A)
    (transform (inversionMatrix n) B)
  rw [mulVec_zero, smul_zero, zero_add, hn, sub_add_cancel, mirror_cancel, mirror_cancel, ha,
    project_eq_st, project_eq_st, BasisKernel.st_transform hQ, BasisKernel.st_transform hQ,
    ← contract_transform hQ, mirror_cancel, ← reflection_transport hQ, mirror_cancel,
    ← reflection_scale hr.ne', hn] at he
  rw [he, radius_rev x y, BasisKernel.edge_rev x y, project_eq_st, project_eq_st,
    ← div_mul_eq_mul_div]

end StressTensor.IsingIII.TTT.Wick
end

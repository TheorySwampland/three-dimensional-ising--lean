module

public import StressTensor.IsingIII.TTT.BasisKernel.Basic
public import StressTensor.Conservation.Inversion.Covariance
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Transport the divergence of a tensor-valued distribution tested
against matrices through a constant orthogonal similarity. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.BasisKernel

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

variable {x : Point 2} {Q : Tensor} {r c : ℝ}

private theorem direction_sum (hQ : Q.transpose * Q = 1) (i : Fin 3) :
    ∑ d, Q d i • Q.transpose.col d = (Pi.single i 1 : Point 2) := by
  funext j
  have he := congrArg (fun M : Tensor => M i j) hQ
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col_apply, transpose_apply,
    Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using he

private theorem rotate_unit (Q : Tensor) (d b : Fin 3) :
    transform Q.transpose (single d b 1) =
      ∑ j, ∑ i, (Q d i * Q b j) • (single i j 1 : Tensor) := by
  conv => rhs; rw [Finset.sum_comm]
  conv => lhs; rw [matrix_eq_sum_single (transform Q.transpose (single d b 1))]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_single, smul_eq_mul, mul_one, transform, single_eq_single_vecMulVec_single,
    mul_vecMulVec, vecMulVec_mul, vecMul_transpose, mulVec_single_one, mulVec_single_one,
    vecMulVec_apply, col_apply, col_apply, transpose_apply, transpose_apply]

private theorem derivative_trace (hQ : Q.transpose * Q = 1)
    (L : Tensor →ₗ[ℝ] Point 2 →L[ℝ] ℝ) (b : Fin 3) :
    (∑ d, L (transform Q.transpose (single d b 1)) (Q.transpose.col d)) =
      ∑ j, Q b j * ∑ i : Fin 3, L (single i j 1) (Pi.single i 1) := by
  simp only [rotate_unit, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← direction_sum hQ i, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_smul, smul_eq_mul]
  ring

private def differential (G : Point 2 → Tensor →ₗ[ℝ] ℝ)
    (hg : ∀ B, DifferentiableAt ℝ (fun z => G z B) x) :
    Tensor →ₗ[ℝ] Point 2 →L[ℝ] ℝ where
  toFun B := fderiv ℝ (fun z => G z B) x
  map_add' B D := by simp only [map_add, fderiv_fun_add (hg B) (hg D)]
  map_smul' r B := by simp only [map_smul, smul_eq_mul, fderiv_const_mul (hg B), RingHom.id_apply]

/-- Divergence-free tested tensors remain divergence-free after an
orthogonal similarity and the associated change of both matrix indices. -/
theorem similarity_div (hQ : Q.transpose * Q = 1) (hr : 0 < r)
    {F : Point 2 → Tensor → ℝ} {G : Point 2 → Tensor →ₗ[ℝ] ℝ}
    (hf : ∀ B, DifferentiableAt ℝ (fun z => F z B) (r • Q.mulVec x))
    (hg : ∀ B, DifferentiableAt ℝ (fun z => G z B) x)
    (he : ∀ z B, F (r • Q.mulVec z) B = c * G z (transform Q.transpose B))
    (hz : ∀ b, (∑ d : Fin 3, fderiv ℝ (fun z => G z (single d b 1)) x (Pi.single d 1)) = 0)
    (b : Fin 3) :
    (∑ d : Fin 3, fderiv ℝ (fun z => F z (single d b 1)) (r • Q.mulVec x) (Pi.single d 1)) = 0 := by
  let M : Point 2 →L[ℝ] Point 2 := r • Q.toLin'.toContinuousLinearMap
  have hv (d : Fin 3) : M (Q.transpose.col d) = r • (Pi.single d 1 : Point 2) := by
    change r • Q.mulVec (Q.transpose.col d) = _
    rw [← mulVec_single_one, mulVec_mulVec, mul_eq_one_symm hQ, one_mulVec]
  let L := differential G hg
  have hd (d : Fin 3) :
      r * fderiv ℝ (fun z => F z (single d b 1)) (r • Q.mulVec x) (Pi.single d 1) =
        c * L (transform Q.transpose (single d b 1)) (Q.transpose.col d) := by
    have h₁ : (fun z => F z (single d b 1)) ∘ M =
        fun z => c * G z (transform Q.transpose (single d b 1)) := funext fun z => he z _
    have h₂ := ((hf (single d b 1)).hasFDerivAt.comp (f := M) x M.hasFDerivAt).fderiv
    rw [h₁, fderiv_const_mul (hg _)] at h₂
    have h₃ := DFunLike.congr_fun h₂.symm (Q.transpose.col d)
    rw [ContinuousLinearMap.comp_apply, hv, map_smul, smul_eq_mul, smul_apply,
      smul_eq_mul] at h₃
    exact h₃
  apply mul_left_cancel₀ hr.ne'
  rw [Finset.mul_sum, mul_zero]
  simp only [hd, ← Finset.mul_sum, derivative_trace hQ L]
  have hz' (j : Fin 3) : (∑ i : Fin 3, L (single i j 1) (Pi.single i 1)) = 0 := hz j
  simp only [hz', mul_zero, Finset.sum_const_zero]

end StressTensor.IsingIII.TTT.BasisKernel
end

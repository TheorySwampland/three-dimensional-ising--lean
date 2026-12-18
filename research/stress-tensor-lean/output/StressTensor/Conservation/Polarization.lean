module

public import StressTensor.Conservation.Basic
public import StressTensor.TwoPoint.Main
import StressTensor.Template

/-! Eliminate the restriction on the test matrices in the TT formula.
A derivative tests against a single matrix entry, and the positive word
opposite it can carry an arbitrary polarization. -/

@[expose] public section
noncomputable section
namespace StressTensor.Conservation

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint

variable {K : MixedKernel} {Δ : ℝ} {x y : Point 2}

/-- Symmetric trace-free part of a polarization. -/
def stf (B : Tensor) : Tensor :=
  (2 : ℝ)⁻¹ • (B + B.transpose) + (-(B.trace / 3)) • (1 : Tensor)

theorem stf_symm (B : Tensor) : (stf B).IsSymm := by
  change (stf B).transpose = _
  simp only [stf, transpose_add, transpose_smul, transpose_transpose, transpose_one]
  rw [add_comm B.transpose B]

theorem stf_trace (B : Tensor) : (stf B).trace = 0 := by
  simp only [stf, trace_add, trace_smul, trace_transpose, trace_one, Fintype.card_fin,
    smul_eq_mul]
  norm_num
  ring

private theorem transpose_left (ht : IsSymmetricTraceless K) (hxy : x ≠ y) (A B : Tensor) :
    pair K x y A.transpose B = pair K x y A B := by
  have h := (ht 2 0 ![x,y] Fin.elim0 (pair_separated hxy) ![A,B] 0).1
  have he : Function.update ![A,B] (0 : Fin 2) (![A,B] 0).transpose = ![A.transpose,B] := by
    funext i
    fin_cases i <;> simp
  rw [he] at h
  exact h

theorem pair_stf (ht : IsSymmetricTraceless K) (hxy : x ≠ y) (A B : Tensor) :
    pair K x y A (stf B) = pair K x y A B := by
  obtain ⟨h₁,h₂⟩ := ht 2 0 ![x,y] Fin.elim0 (pair_separated hxy) ![A,B] 1
  have he (C : Tensor) : Function.update ![A,B] (1 : Fin 2) C = ![A,C] := by
    funext i
    fin_cases i <;> simp
  rw [he] at h₁ h₂
  change pair K x y A B.transpose = pair K x y A B at h₁
  change pair K x y A 1 = 0 at h₂
  rw [stf, pair_add_right, pair_smul_right, pair_smul_right, pair_add_right, h₁, h₂]
  ring

theorem pair_component (hp : IsPrimary Δ K) (ht : IsSymmetricTraceless K)
    (hxy : x ≠ y) (B : Tensor) (d b : Fin 3) :
    K 2 0 ![x,y] Fin.elim0 ![Matrix.single d b 1, B] =
      coefficient K / radius (y-x) ^ 6 *
        transform (inversionMatrix (y-x)) (stf B) d b := by
  let A : Tensor := Matrix.single d b 1
  have ha : (A + A.transpose).IsSymm := by
    change (A + A.transpose).transpose = _
    rw [transpose_add, transpose_transpose, add_comm]
  have h := formula hp hxy (A + A.transpose) (stf B) ha (stf_trace B)
  have hc (T : Tensor) (hT : T.IsSymm) : contract (A + A.transpose) T = T d b + T d b := by
    have hadd : contract (A + A.transpose) T = contract A T + contract A.transpose T := by
      simp only [contract, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hadd, show A = Matrix.single d b (1 : ℝ) from rfl, transpose_single,
      contract_single, contract_single, one_mul, one_mul, hT.apply d b]
  change pair K x y (A + A.transpose) (stf B) = _ at h
  rw [pair_stf ht hxy, pair_add_left, transpose_left ht hxy, hc _ (transform_symm _ (stf_symm B))] at h
  change pair K x y A B = _
  linarith only [h]

end StressTensor.Conservation
end

module

public import StressTensor.IsingIII.RadialSpin.Odd.Field
public import StressTensor.IsingIII.RadialSpin.Proportional
public import UniqueCFT.Conformal.Radial.Cubic
import Mathlib.Tactic.FinCases

/-! Coordinate entries of a linear tensor reading. Each reflected index
contributes a sign, so the three coordinate mirrors together act only by
the common reflection parity. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {W : Tensor →ₗ[ℝ] Space μ}

theorem sum_entries (W : Tensor →ₗ[ℝ] Space μ) (A : Tensor) :
    W A = ∑ i, ∑ j, A i j • entries W i j := by
  conv => lhs; rw [Matrix.matrix_eq_sum_single A]
  simp only [map_sum, entries, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

theorem entries_zero (he : ∀ i j, entries W i j = 0) : W = 0 := by
  apply LinearMap.ext
  intro A
  rw [sum_entries]
  simp only [he, smul_zero, Finset.sum_const_zero, LinearMap.zero_apply]

theorem entries_symm (hs : ∀ A, W A.transpose = W A) (i j : Fin 3) :
    entries W i j = entries W j i := by
  rw [entries, entries, ← Matrix.transpose_single, hs]

theorem entries_trace (ht : W 1 = 0) : (∑ i, entries W i i) = 0 := by
  unfold entries
  rw [← map_sum, Matrix.sum_single_one, ht]

private theorem reflect_axis (k i : Fin 3) :
    (householder (axis k)).mulVec (axis i) = (if k = i then -1 else 1 : ℝ) • axis i := by
  rw [← mirror_motion]
  funext j
  rw [mirror_axis, Pi.smul_apply]
  by_cases h : i = j
  · subst j
    simp [eq_comm]
  simp [axis_other h]

private theorem reflect_single (k i j : Fin 3) :
    transform (householder (axis k)) (Matrix.single i j 1) =
      ((if k = i then -1 else 1 : ℝ) * (if k = j then -1 else 1 : ℝ)) • Matrix.single i j 1 := by
  have he : (Matrix.single i j 1 : Tensor) = Matrix.vecMulVec (axis i) (axis j) :=
    Matrix.single_eq_single_vecMulVec_single i j
  rw [he, transform, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose,
    reflect_axis, reflect_axis, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul]

theorem entries_mirror {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hr : ∀ w ≠ 0, ∀ A, W (transform (householder w) A) = ε • reflect hμ w (W A))
    (k i j : Fin 3) :
    reflect hμ (axis k) (entries W i j) =
      (ε * (if k = i then -1 else 1 : ℝ) * (if k = j then -1 else 1 : ℝ)) • entries W i j := by
  have hk : axis k ≠ 0 := by
    intro hz
    have he := axis_self k
    rw [hz, Pi.zero_apply] at he
    exact zero_ne_one he
  have hsq : ε * ε = 1 := by rcases hε with rfl | rfl <;> simp
  have hm := hr _ hk (Matrix.single i j 1)
  rw [reflect_single, map_smul] at hm
  rw [entries, mul_assoc, ← smul_smul, hm, smul_smul, hsq, one_smul]

theorem tensor_inversion {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hr : ∀ w ≠ 0, ∀ A, W (transform (householder w) A) = ε • reflect hμ w (W A))
    (A : Tensor) : invert hμ (W A) = ε • W A := by
  have he (i j : Fin 3) : invert hμ (entries W i j) = ε • entries W i j := by
    rw [← invert_axis]
    simp only [entries_mirror hμ hε hr, map_smul, smul_smul]
    congr 1
    rcases hε with rfl | rfl <;> fin_cases i <;> fin_cases j <;> norm_num
  rw [sum_entries]
  simp only [map_sum, map_smul, he, Finset.smul_sum, smul_comm ε]

theorem primary_of_multiplet (hW : Multiplet hμ hcf.1 W) (A : Tensor) :
    UniqueCFT.Radial.Primary hμ hcf.1 3 (W A) := by
  apply (hW.mode A).primary_three hμ (hW.even A)
  rw [tensor_inversion hμ (ε := 1) (.inl rfl) (fun w _ B => by rw [one_smul, hW.mirror]),
    one_smul]

theorem trace_of_multiplet (hW : Multiplet hμ hcf.1 W) : (∑ i, entries W i i) = 0 :=
  entries_trace hW.traceless

end StressTensor.IsingIII.RadialSpin.Odd
end

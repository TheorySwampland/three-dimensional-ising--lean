module

public import StressTensor.Mollifier.Weight
import Mathlib.Data.Matrix.Basis

/-! A finite separated tensor patch keeps a real scalar test, a
symmetric polarization and a center with a positive physical scale. -/

@[expose] public section
noncomputable section
namespace StressTensor.Experiment.Cover

open QFTInfra.Foundation Metric QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

structure Patch {m : ℕ} (f : Fin m → RealTest) where
  A : Tensor
  symm : A.IsSymm
  ρ : RealTest
  c : Point 2
  r : ℝ
  pos : 0 < r
  compact : HasCompactSupport ⇑ρ
  inner : ∀ x ∈ tsupport ⇑ρ, ‖x-c‖ < r / 8
  outer : ∀ i, ∀ y ∈ tsupport ⇑(f i), r / 2 < ‖y-c‖

variable {m : ℕ} {f : Fin m → RealTest}

namespace Patch

def test (P : Patch f) (x : Point 2) : Tensor := P.ρ x • P.A

theorem valid (P : Patch f) : IsTensorTest P.test :=
  Mollifier.weight_test P.symm (P.ρ.smooth ⊤) P.compact

theorem support (P : Patch f) : tsupport P.test ⊆ tsupport ⇑P.ρ :=
  Mollifier.weight_support P.A P.ρ

theorem separated (P : Patch f) (x : Point 2) (hx : x ∈ tsupport P.test)
    (i : Fin m) (y : Point 2) (hy : y ∈ tsupport ⇑(f i)) : 3 * P.r / 8 < ‖y-x‖ := by
  have hd := norm_add_le (y-x) (x-P.c)
  rw [sub_add_sub_cancel] at hd
  linarith only [hd,P.inner x (P.support hx),P.outer i y hy]

end Patch

def symmetrize : Tensor →ₗ[ℝ] Tensor where
  toFun A := (1/2:ℝ) • (A + A.transpose)
  map_add' A B := by
    rw [Matrix.transpose_add,add_add_add_comm,smul_add]
  map_smul' c A := by
    rw [Matrix.transpose_smul,← smul_add,smul_comm]
    rfl

theorem symmetric (A : Tensor) : (symmetrize A).IsSymm := by
  change ((1/2:ℝ) • (A + A.transpose)).transpose = (1/2:ℝ) • (A + A.transpose)
  rw [Matrix.transpose_smul,Matrix.transpose_add,Matrix.transpose_transpose,add_comm]

theorem expand {A : Tensor} (hA : A.IsSymm) :
    A = ∑ i : Fin 3 × Fin 3, A i.1 i.2 • symmetrize (Matrix.single i.1 i.2 1) := by
  have he : symmetrize A = A := by
    change (1/2:ℝ) • (A + A.transpose) = A
    rw [hA.eq,← two_smul ℝ A,smul_smul,one_div,inv_mul_cancel₀ (by norm_num),one_smul]
  rw [Fintype.sum_prod_type]
  calc
    A = symmetrize A := he.symm
    _ = _ := by
      conv => lhs; rw [Matrix.matrix_eq_sum_single A]
      simp only [map_sum,← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]

end StressTensor.Experiment.Cover
end

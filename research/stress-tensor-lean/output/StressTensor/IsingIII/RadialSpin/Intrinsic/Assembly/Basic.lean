module

public import StressTensor.IsingIII.RadialSpin.Odd.Proper.Basic
import Mathlib.Data.Matrix.Basis

/-! Build a real linear polarization map from the nine vectors on a
fixed magnetic sphere. Each matrix unit reads its original component. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open Filter UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology RealInnerProductSpace

variable {μ : FieldLaw} {Δ d : ℝ} {hs : IsScaleCovariant μ Δ}
    (U : Fin 3 → Fin 3 → Space μ)

def assemble : Tensor →ₗ[ℝ] Space μ where
  toFun A := ∑ i, ∑ j, A i j • U i j
  map_add' A B := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

theorem assemble_apply (A : Tensor) : assemble U A = ∑ i, ∑ j, A i j • U i j := rfl

theorem assemble_single (i j : Fin 3) :
    assemble U (Matrix.single i j 1) = U i j := by
  simp [assemble_apply, Matrix.single_apply, ite_and, ite_smul]

theorem assemble_one : assemble U 1 = ∑ i, U i i := by
  rw [← Matrix.sum_single_one, map_sum]
  simp only [assemble_single]

theorem assemble_symmetric (hsym : ∀ i j, U i j = U j i) (A : Tensor) :
    assemble U A.transpose = assemble U A := by
  rw [assemble_apply, assemble_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_apply, hsym j i]

theorem assemble_mode (hm : ∀ i j, Mode hs d (U i j)) (A : Tensor) :
    Mode hs d (assemble U A) := by
  intro t ht
  rw [assemble_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, hm i j t ht, smul_comm]

/-- Every linear polarization map is recovered from its Cartesian entries. -/
theorem assemble_entries (W : Tensor →ₗ[ℝ] Space μ) :
    assemble (fun i j => W (Matrix.single i j 1)) = W := by
  apply LinearMap.ext
  intro A
  conv => rhs; rw [Matrix.matrix_eq_sum_single A]
  simp only [assemble_apply, map_sum, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

end StressTensor.IsingIII.RadialSpin.Intrinsic
end

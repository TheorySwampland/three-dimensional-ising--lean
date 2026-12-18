module

public import StressTensor.Unitarity.Tensor
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Lattice

/-! Contract the complete radial multiplet against an unconstrained
polarization in the same convention as the microscopic tensor. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unitarity

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p m μ)
    (hcf : IsConformalField μ Δ) (u : prim hμ hcf.1 3)

def contractTensor : Tensor →ₗ[ℝ] Space μ where
  toFun A := ∑ i, ∑ j, A i j • shearTensor hμ hcf u i j
  map_add' A B := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [RingHom.id_apply, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

theorem contractTensor_apply (A : Tensor) :
    contractTensor hμ hcf u A = ∑ i, ∑ j, A i j • shearTensor hμ hcf u i j := rfl

theorem contractTensor_single (i j : Fin 3) (a : ℝ) :
    contractTensor hμ hcf u (Matrix.single i j a) = a • shearTensor hμ hcf u i j := by
  simp [contractTensor_apply, Matrix.single_apply, ite_smul, ite_and, Finset.sum_ite_irrel]

theorem contractTensor_transpose (A : Tensor) :
    contractTensor hμ hcf u A.transpose = contractTensor hμ hcf u A := by
  rw [contractTensor_apply, contractTensor_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_apply, shearTensor_symmetric hμ hcf u j i]

theorem contractTensor_one : contractTensor hμ hcf u 1 = 0 := by
  simp [contractTensor_apply, Matrix.one_apply, ite_smul, shearTensor_trace]

theorem contractTensor_primary (A : Tensor) :
    Primary hμ hcf.1 3 (contractTensor hμ hcf u A) := by
  rw [← mem_prim, contractTensor_apply]
  exact Submodule.sum_mem _ (fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (shearTensor_primary hμ hcf u i j))

end StressTensor.Unitarity
end

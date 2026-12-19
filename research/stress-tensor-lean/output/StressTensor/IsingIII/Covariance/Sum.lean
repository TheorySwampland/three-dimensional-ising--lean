module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance.Definition
public import StressTensor.Agreement.Expansion
import StressTensor.Center

/-! Finite support, integrability and exact centering of the microscopic
stress sum on every positive mesh. -/

@[expose] public section
namespace StressTensor.IsingIII.Covariance

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open scoped Topology

variable {H : Point 2 → Tensor} {a : ℝ} {S : Finset Site}

/-- The same finite set works for all spin configurations, including
when the stencils of distinct sites overlap. -/
theorem stressSum_eq_sum (ℓ : ℝ × ℝ) (hS : ∀ x ∉ S, H (latticePoint a x) = 0)
    (σ : SpinConfiguration) :
    stressSum ℓ H a σ = ∑ x ∈ S, contract (latticeTensor ℓ σ x) (H (latticePoint a x)) := by
  exact tsum_eq_sum fun x hx => by simp [hS x hx, contract]

theorem continuous_stressSum (ℓ : ℝ × ℝ) (ha : 0 < a) (hH : IsTensorTest H) :
    Continuous (stressSum ℓ H a) := by
  obtain ⟨S, hS⟩ := Agreement.finite_tensor ha hH
  rw [funext (stressSum_eq_sum ℓ hS)]
  simp only [contract_comm (latticeTensor _ _ _)]
  exact continuous_finsetSum _ fun x _ => continuous_contract ℓ x _

theorem measurable_stressSum (ℓ : ℝ × ℝ) (ha : 0 < a) (hH : IsTensorTest H) :
    Measurable (stressSum ℓ H a) :=
  (continuous_stressSum ℓ ha hH).measurable

variable (ν : CriticalState) (ℓ : ℝ × ℝ)

theorem integrable_stressSum (ha : 0 < a) (hH : IsTensorTest H) :
    Integrable (stressSum ℓ H a) ν.val.toMeasure :=
  (continuous_stressSum ℓ ha hH).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integrable_stressSum_sq (ha : 0 < a) (hH : IsTensorTest H) :
    Integrable (fun σ => (stressSum ℓ H a σ) ^ 2) ν.val.toMeasure :=
  ((continuous_stressSum ℓ ha hH).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Exact centering holds for every polarization before any mesh limit. -/
theorem integral_contract_zero (x : Site) (A : Tensor) :
    (∫ σ, contract (latticeTensor ℓ σ x) A ∂ν.val.toMeasure) = 0 := by
  have hi (i j : Fin 3) :
      Integrable (fun σ => latticeTensor ℓ σ x i j * A i j) ν.val.toMeasure :=
    ((continuous_entry ℓ x i j).integrable_of_hasCompactSupport
      (.of_compactSpace _)).mul_const _
  unfold contract
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  exact Finset.sum_eq_zero fun i _ => by
    rw [integral_finsetSum _ fun j _ => hi i j]
    simp only [integral_mul_const, tensor_mean, zero_mul, Finset.sum_const_zero]

theorem integral_stressSum_zero (ha : 0 < a) (hH : IsTensorTest H) :
    (∫ σ, stressSum ℓ H a σ ∂ν.val.toMeasure) = 0 := by
  obtain ⟨S, hS⟩ := Agreement.finite_tensor ha hH
  simp only [stressSum_eq_sum ℓ hS]
  rw [integral_finsetSum]
  · exact Finset.sum_eq_zero fun x _ => integral_contract_zero ν ℓ x _
  intro x _
  simp only [contract_comm (latticeTensor _ _ _)]
  exact (continuous_contract ℓ x _).integrable_of_hasCompactSupport (.of_compactSpace _)

end StressTensor.IsingIII.Covariance

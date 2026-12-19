module

public import StressTensor.IsingIII.Covariance.Summable
import StressTensor.Template

/-! A single summable envelope for all pairs of test matrices with
bounded entries, including test matrices that vary from site to site. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K : MixedKernel} {C : ℝ}

/-- A contraction with a matrix unit reads a single component. -/
def matrixUnit (i : Fin 3 × Fin 3) : Tensor := Matrix.single i.1 i.2 1

/-- Sum the absolute values before combining the matrix entries. -/
def envelope (ν : CriticalState) (ℓ : ℝ × ℝ) (x : Site) : ℝ :=
  ∑ i, ∑ j, |latticeCovariance ν ℓ (matrixUnit i) (matrixUnit j) x|

theorem envelope_nonneg (ν : CriticalState) (ℓ : ℝ × ℝ) (x : Site) :
    0 ≤ envelope ν ℓ x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem envelope_summable (ht : HasStressTwoPoint ν z ℓ C K) :
    Summable (envelope ν ℓ) := by
  unfold envelope
  exact summable_sum fun i _ => summable_sum fun j _ => summable_abs ht (matrixUnit i) (matrixUnit j)

/-- Bilinearity in both test matrices holds at every lattice displacement. -/
theorem covariance_entries (ν : CriticalState) (ℓ : ℝ × ℝ) (A D : Tensor) (x : Site) :
    latticeCovariance ν ℓ A D x =
      ∑ i : Fin 3 × Fin 3, ∑ j : Fin 3 × Fin 3, (A i.1 i.2 * D j.1 j.2) *
        latticeCovariance ν ℓ (matrixUnit i) (matrixUnit j) x := by
  have expand (P Q : Tensor) :
      contract P Q = ∑ i : Fin 3 × Fin 3, P i.1 i.2 * Q i.1 i.2 :=
    by simp only [Fintype.sum_prod_type, contract]
  have hi (i j : Fin 3 × Fin 3) : Integrable (fun σ =>
      A i.1 i.2 * latticeTensor ℓ σ 0 i.1 i.2 *
        (D j.1 j.2 * latticeTensor ℓ σ x j.1 j.2)) ν.val.toMeasure := by
    apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
    fun_prop
  simp only [latticeCovariance, matrixUnit, contract_single, one_mul]
  simp only [expand, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ => mul_mul_mul_comm ..)

/-- A bound uniform in the two test matrices, so that each can vary
independently over the physical window. -/
theorem covariance_le (ν : CriticalState) (ℓ : ℝ × ℝ) {A D : Tensor} {M : ℝ}
    (hA : ∀ i j, |A i j| ≤ M) (hD : ∀ i j, |D i j| ≤ M) (x : Site) :
    |latticeCovariance ν ℓ A D x| ≤ M ^ 2 * envelope ν ℓ x := by
  have hM := (abs_nonneg _).trans (hA 0 0)
  rw [covariance_entries, envelope]
  simp only [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul, sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hA _ _) (hD _ _) (abs_nonneg _) hM) (abs_nonneg _)

end StressTensor.IsingIII.Covariance
end

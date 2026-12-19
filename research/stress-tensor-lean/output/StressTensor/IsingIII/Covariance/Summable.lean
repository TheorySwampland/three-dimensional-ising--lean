module

public import StressTensor.IsingIII.Covariance.Decay
public import StressTensor.Conservation.Polarization
import StressTensor.Template
import UniqueCFT.Analysis.HarmonicProfile
import NonzeroQFT.TileDecay

/-! The two powers in the covariance weight leave a summable fourth
power in dimension three. Projection onto symmetric traceless matrices
also gives absolute summability for each individual lattice entry. -/

@[expose] public section
namespace StressTensor.IsingIII.Covariance

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open scoped Topology
open ConstructiveQFT.Model.Ising3D.ScalingLimit (summable_one_add_latticePoint_norm_pow_inv)
open StressTensor.Conservation (stf stf_symm stf_trace)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K : MixedKernel} {C : ℝ}

/-- In the Euclidean weight, the remaining inverse fourth power is bounded
by the corresponding summable weight for the product norm. -/
theorem weighted_of_decay {f : Site → ℝ}
    (hf : ∃ M : ℝ, 0 < M ∧ ∀ x : Site, |f x| ≤ M / (1 + radius (latticePoint 1 x)) ^ 6) :
    Summable (fun x : Site => (1 + radius (latticePoint 1 x) ^ 2) * |f x|) := by
  obtain ⟨M, hM, h⟩ := hf
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    (summable_one_add_latticePoint_norm_pow_inv.mul_left M)
  intro x
  let y := latticePoint 1 x
  have hr : 0 ≤ radius y := Real.sqrt_nonneg _
  have hw : 1 + radius y ^ 2 ≤ (1 + radius y) ^ 2 := by nlinarith only [hr]
  calc
    _ ≤ (1 + radius y) ^ 2 * (M / (1 + radius y) ^ 6) :=
      mul_le_mul hw (h x) (abs_nonneg _) (sq_nonneg _)
    _ = M * (1 + radius y)⁻¹ ^ 4 := by
      rw [inv_pow, ← div_eq_mul_inv]
      field_simp
    _ ≤ M * (1 + ‖y‖)⁻¹ ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (inv_anti₀ (by positivity) (add_le_add_right (UniqueCFT.norm_le_euclidean_radius y) _))
        4) hM.le

/-- Projecting the test matrix changes no contraction, even at a repeated site. -/
theorem contract_stf (ℓ : ℝ × ℝ) (σ : SpinConfiguration) (x : Site) (A : Tensor) :
    contract (stf A) (latticeTensor ℓ σ x) = contract A (latticeTensor ℓ σ x) := by
  have hadd (B D : Tensor) : contract (B + D) (latticeTensor ℓ σ x) =
      contract B (latticeTensor ℓ σ x) + contract D (latticeTensor ℓ σ x) := by
    simp only [contract, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  rw [stf, hadd, contract_smul_left, hadd, contract_transpose, contract_smul_left,
    contract_one, tensor_trace]
  ring

/-- This version permits the nonsymmetric matrix units used to read
individual components of the covariance. -/
theorem summable_abs (ht : HasStressTwoPoint ν z ℓ C K) (A D : Tensor) :
    Summable (fun x => |latticeCovariance ν ℓ A D x|) := by
  have hw := weighted_of_decay
    (decay ht (stf_symm A) (stf_trace A) (stf_symm D) (stf_trace D))
  have he : latticeCovariance ν ℓ (stf A) (stf D) = latticeCovariance ν ℓ A D := by
    funext x
    simp only [latticeCovariance, contract_stf]
  rw [he] at hw
  exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun _ =>
    le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))) hw

end StressTensor.IsingIII.Covariance

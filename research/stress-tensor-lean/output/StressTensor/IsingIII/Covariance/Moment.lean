module

public import StressTensor.IsingIII.Covariance.Sum
public import StressTensor.IsingIII.Covariance.Envelope
import StressTensor.Experiment.Scale.Translation
import StressTensor.Reflection.Translate
import StressTensor.Agreement.Sum

/-! Expand the second moment on a finite support. Translation invariance
reduces each row to a single summable series, with no exclusion of
overlapping pairs. -/

@[expose] public section
namespace StressTensor.IsingIII.Covariance

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open scoped Topology
open StressTensor.Contact (physicalBox test_bound)
open UniqueCFT.Mixing (shiftReading)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K : MixedKernel} {C M a : ℝ} {H : Point 2 → Tensor} {S : Finset Site}

/-- Stationarity translates both stencils together, including at zero
displacement. The two matrices retain their original order. -/
theorem covariance_translate (ν : CriticalState) (ℓ : ℝ × ℝ) (x y : Site) (A D : Tensor) :
    (∫ σ, contract (latticeTensor ℓ σ x) A * contract (latticeTensor ℓ σ y) D
      ∂ν.val.toMeasure) = latticeCovariance ν ℓ A D (y - x) := by
  have he := Experiment.Scale.integral_translate ν x (fun σ =>
    contract A (latticeTensor ℓ σ 0) * contract D (latticeTensor ℓ σ (y - x)))
  simpa only [shiftReading, ← tensor_translate, zero_add, sub_add_cancel,
    contract_comm (latticeTensor _ _ _), latticeCovariance] using he

/-- Exact second moment as a finite double sum of lattice covariances. -/
theorem second_moment_eq_sum (ν : CriticalState) (ℓ : ℝ × ℝ)
    (hS : ∀ x ∉ S, H (latticePoint a x) = 0) :
    (∫ σ, (stressSum ℓ H a σ) ^ 2 ∂ν.val.toMeasure) =
      ∑ x ∈ S, ∑ y ∈ S, latticeCovariance ν ℓ (H (latticePoint a x))
        (H (latticePoint a y)) (y - x) := by
  have hi (x y : Site) : Integrable (fun σ =>
      contract (latticeTensor ℓ σ x) (H (latticePoint a x)) *
      contract (latticeTensor ℓ σ y) (H (latticePoint a y))) ν.val.toMeasure := by
    simp only [contract_comm (latticeTensor _ _ _)]
    exact ((continuous_contract ℓ x _).mul (continuous_contract ℓ y _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [stressSum_eq_sum ℓ hS, sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hi x y]
  exact Finset.sum_congr rfl fun y _ => covariance_translate ν ℓ x y _ _

/-- Each row has a bound independent of the finite set and its center. -/
theorem row_bound (ht : HasStressTwoPoint ν z ℓ C K) (S : Finset Site)
    (P : Site → Tensor) (hP : ∀ x i j, |P x i j| ≤ M) (x : Site) :
    ∑ y ∈ S, latticeCovariance ν ℓ (P x) (P y) (y - x) ≤
      M ^ 2 * ∑' u, envelope ν ℓ u := by
  have hs := (Equiv.subRight x).summable_iff.mpr (envelope_summable ht)
  calc
    _ ≤ ∑ y ∈ S, M ^ 2 * envelope ν ℓ (y - x) :=
      Finset.sum_le_sum fun y _ =>
        (le_abs_self _).trans (covariance_le ν ℓ (hP x) (hP y) _)
    _ = M ^ 2 * ∑ y ∈ S, envelope ν ℓ (y - x) := (Finset.mul_sum ..).symm
    _ ≤ M ^ 2 * ∑' u, envelope ν ℓ u := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact (hs.sum_le_tsum S fun _ _ => envelope_nonneg ν ℓ _).trans_eq
        ((Equiv.subRight x).tsum_eq _)

/-- The bound holds on the entire mesh interval (0,1]. Adding one
keeps the constant positive even for the identically zero test. -/
theorem second_moment_bound (ht : HasStressTwoPoint ν z ℓ C K) (hH : IsTensorTest H) :
    ∃ B : ℝ, 0 < B ∧ ∀ a : ℝ, 0 < a → a ≤ 1 →
      (∫ σ, (stressSum ℓ H a σ) ^ 2 ∂ν.val.toMeasure) ≤ B / a ^ 3 := by
  obtain ⟨R, L, hw⟩ := test_bound (f := (Fin.elim0 : Fin 0 → RealTest)) hH (fun i => Fin.elim0 i)
  have hR := zero_le_one.trans hw.radius
  let P := L ^ 2 * ∑' u, envelope ν ℓ u
  have hP : 0 ≤ P := mul_nonneg (sq_nonneg _) (tsum_nonneg (envelope_nonneg ν ℓ))
  refine ⟨(2 * R + 1) ^ 3 * P + 1, by positivity, fun a ha ha' => ?_⟩
  rw [second_moment_eq_sum ν ℓ (hw.tensor_off ha), le_div_iff₀ (pow_pos ha 3)]
  have hb := Finset.sum_le_sum (s := physicalBox R a) fun x _ =>
    row_bound ht (physicalBox R a) (fun u => H (latticePoint a u))
      (fun _ => hw.tensor _) x
  refine (mul_le_mul_of_nonneg_right hb (pow_pos ha 3).le).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (Agreement.physical_box_volume ha ha' hR) hP).trans
    (le_add_of_nonneg_right zero_le_one)

end StressTensor.IsingIII.Covariance

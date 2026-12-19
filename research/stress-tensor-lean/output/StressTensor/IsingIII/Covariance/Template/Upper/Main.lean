module

public import StressTensor.IsingIII.Covariance.Template.Upper.Envelope
public import Mathlib.Probability.Moments.Variance
import StressTensor.Template
import StressTensor.Experiment.Scale.Translation
import StressTensor.Agreement.Sum

/-! The variance of a compactly tested fixed tensor is bounded by a
constant times the number of cells in a fixed physical box. -/

@[expose] public section
namespace StressTensor.IsingIII.Covariance.Template.Upper

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {ν : CriticalState} {B : SpinConfiguration → Site → Tensor} {r : ℕ}
    {H : Point 2 → Tensor} {a : ℝ} {C M : ℝ} {S : Finset Site}

open StressTensor.Contact (physicalBox test_bound)
open UniqueCFT.Mixing (shiftReading)

/-- Centering identifies the second moment with the variance exactly. -/
theorem variance_eq_second (hB : IsFixed ν B r) (ha : 0 < a) (hH : IsTensorTest H) :
    ProbabilityTheory.variance (templateSum B H a) ν.val.toMeasure =
      ∫ σ, (templateSum B H a σ) ^ 2 ∂ν.val.toMeasure :=
  ProbabilityTheory.variance_of_integral_eq_zero
    (continuous_templateSum hB ha hH).aemeasurable (integral_templateSum_zero hB ha hH)

theorem pair_translate (hB : IsFixed ν B r) (x y : Site) (A D : Tensor) :
    (∫ σ, contract (B σ x) A * contract (B σ y) D ∂ν.val.toMeasure) =
      pair ν B A D (y - x) := by
  have he := Experiment.Scale.integral_translate ν x (fun σ =>
    contract A (B σ 0) * contract D (B σ (y - x)))
  simpa only [shiftReading, ← hB.translate, zero_add, sub_add_cancel,
    contract_comm (B _ _), pair] using he

/-- No condition on the spacing is needed once the finite support is given. -/
theorem second_moment_eq_sum (hB : IsFixed ν B r)
    (hS : ∀ x ∉ S, H (latticePoint a x) = 0) :
    (∫ σ, (templateSum B H a σ) ^ 2 ∂ν.val.toMeasure) =
      ∑ x ∈ S, ∑ y ∈ S, pair ν B (H (latticePoint a x)) (H (latticePoint a y)) (y - x) := by
  have hi (x y : Site) : Integrable (fun σ =>
      contract (B σ x) (H (latticePoint a x)) *
      contract (B σ y) (H (latticePoint a y))) ν.val.toMeasure :=
    ((continuous_contract hB x _).mul (continuous_contract hB y _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [templateSum_eq_sum B hS, sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hi x y]
  exact Finset.sum_congr rfl fun y _ => pair_translate hB x y _ _

theorem row_bound (hB : IsFixed ν B r) (hm : HasMoving ν B C) (S : Finset Site)
    (P : Site → Tensor) (hP : ∀ x i j, |P x i j| ≤ M) (x : Site) :
    ∑ y ∈ S, pair ν B (P x) (P y) (y - x) ≤ M ^ 2 * ∑' u, entryEnvelope ν B u := by
  have hs := (Equiv.subRight x).summable_iff.mpr (summable_entryEnvelope hB hm)
  calc
    _ ≤ ∑ y ∈ S, M ^ 2 * entryEnvelope ν B (y - x) :=
      Finset.sum_le_sum fun y _ =>
        (le_abs_self _).trans (pair_le hB (hP x) (hP y) _)
    _ = M ^ 2 * ∑ y ∈ S, entryEnvelope ν B (y - x) := (Finset.mul_sum ..).symm
    _ ≤ M ^ 2 * ∑' u, entryEnvelope ν B u := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact (hs.sum_le_tsum S fun _ _ => entryEnvelope_nonneg ν B _).trans_eq
        ((Equiv.subRight x).tsum_eq _)

/-- The same constant works at every spacing up to one, even for a test
with identically vanishing traceless part. -/
theorem second_moment_bound (hB : IsFixed ν B r) (hm : HasMoving ν B C) (hH : IsTensorTest H) :
    ∃ M : ℝ, 0 < M ∧ ∀ a : ℝ, 0 < a → a ≤ 1 →
      (∫ σ, (templateSum B H a σ) ^ 2 ∂ν.val.toMeasure) ≤ M / a ^ 3 := by
  obtain ⟨R, L, hw⟩ := test_bound (f := (Fin.elim0 : Fin 0 → RealTest)) hH (fun i => Fin.elim0 i)
  have hR := zero_le_one.trans hw.radius
  let P := L ^ 2 * ∑' u, entryEnvelope ν B u
  have hP : 0 ≤ P := mul_nonneg (sq_nonneg _) (tsum_nonneg (entryEnvelope_nonneg ν B))
  refine ⟨(2 * R + 1) ^ 3 * P + 1, by positivity, fun a ha ha' => ?_⟩
  rw [second_moment_eq_sum hB (hw.tensor_off ha), le_div_iff₀ (pow_pos ha 3)]
  have hb := Finset.sum_le_sum (s := physicalBox R a) fun x _ =>
    row_bound hB hm (physicalBox R a) (fun u => H (latticePoint a u))
      (fun _ => hw.tensor _) x
  refine (mul_le_mul_of_nonneg_right hb (pow_pos ha 3).le).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (Agreement.physical_box_volume ha ha' hR) hP).trans
    (le_add_of_nonneg_right zero_le_one)

theorem variance_bound (hB : IsFixed ν B r) (hm : HasMoving ν B C) (hH : IsTensorTest H) :
    ∃ M : ℝ, 0 < M ∧ ∀ a : ℝ, 0 < a → a ≤ 1 →
      ProbabilityTheory.variance (templateSum B H a) ν.val.toMeasure ≤ M / a ^ 3 := by
  obtain ⟨M, hM, h⟩ := second_moment_bound hB hm hH
  refine ⟨M, hM, fun a ha ha' => ?_⟩
  rw [variance_eq_second hB ha hH]
  exact h a ha ha'

end StressTensor.IsingIII.Covariance.Template.Upper

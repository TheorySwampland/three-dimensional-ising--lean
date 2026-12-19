module

public import StressTensor.IsingIII.Covariance.Template.Upper.Sum
public import StressTensor.IsingIII.Covariance.Template.Upper.Decay
public import StressTensor.IsingIII.Covariance.Envelope
import StressTensor.Template

/-! A summable entrywise envelope bounds every row of the covariance
matrix of a fixed local tensor tested on a compact physical window. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Template.Upper

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {ν : CriticalState} {B : SpinConfiguration → Site → Tensor} {r : ℕ}
    {C M : ℝ}

/-- Sum of absolute pairings of the nine coordinates with one another. -/
def entryEnvelope (ν : CriticalState) (B : SpinConfiguration → Site → Tensor) (x : Site) : ℝ :=
  ∑ i, ∑ j, |pair ν B (matrixUnit i) (matrixUnit j) x|

theorem entryEnvelope_nonneg (ν : CriticalState) (B : SpinConfiguration → Site → Tensor)
    (x : Site) : 0 ≤ entryEnvelope ν B x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem summable_entryEnvelope (hB : IsFixed ν B r) (hm : HasMoving ν B C) :
    Summable (entryEnvelope ν B) := by
  unfold entryEnvelope
  exact summable_sum fun i _ => summable_sum fun j _ =>
    summable_pair hB hm (matrixUnit i) (matrixUnit j)

theorem pair_entries (hB : IsFixed ν B r) (A D : Tensor) (x : Site) :
    pair ν B A D x =
      ∑ i : Fin 3 × Fin 3, ∑ j : Fin 3 × Fin 3, (A i.1 i.2 * D j.1 j.2) *
        pair ν B (matrixUnit i) (matrixUnit j) x := by
  have expand (P Q : Tensor) :
      contract P Q = ∑ i : Fin 3 × Fin 3, P i.1 i.2 * Q i.1 i.2 := by
    simp only [Fintype.sum_prod_type, contract]
  have hi (i j : Fin 3 × Fin 3) : Integrable (fun σ =>
      A i.1 i.2 * B σ 0 i.1 i.2 * (D j.1 j.2 * B σ x j.1 j.2)) ν.val.toMeasure :=
    (((continuous_entry hB 0 i.1 i.2).const_mul _).mul
      ((continuous_entry hB x j.1 j.2).const_mul _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [pair, matrixUnit, contract_single, one_mul]
  simp only [expand, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ => mul_mul_mul_comm ..)

/-- Both polarizations can vary with position under the same bound. -/
theorem pair_le (hB : IsFixed ν B r) {A D : Tensor}
    (hA : ∀ i j, |A i j| ≤ M) (hD : ∀ i j, |D i j| ≤ M) (x : Site) :
    |pair ν B A D x| ≤ M ^ 2 * entryEnvelope ν B x := by
  have hM := (abs_nonneg _).trans (hA 0 0)
  rw [pair_entries hB, entryEnvelope]
  simp only [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul, sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hA _ _) (hD _ _) (abs_nonneg _) hM) (abs_nonneg _)

end StressTensor.IsingIII.Covariance.Template.Upper
end

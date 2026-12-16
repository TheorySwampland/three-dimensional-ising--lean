module

public import NonGaussianQFT.Deletion.DSSVariation
import Mathlib.Tactic.Ring

/-!
The fourth moment of a zero-field spin block. Summing the second variation
of the two-point covariance gives the pairing bound without assumptions on
distinct labels or on the geometry of the graph.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical

variable {V : Type*}

/-- Unnormalized block magnetization. -/
def blockSpin (I : Finset V) (σ : V → Bool) : ℝ := ∑ i ∈ I, DSS.sgn (σ i)

variable [Fintype V] (J : V → V → ℝ) (I : Finset V)

private theorem average_sum (F : V → (V → Bool) → ℝ) :
    DSS.average J 0 (fun σ => ∑ i ∈ I, F i σ) =
      ∑ i ∈ I, DSS.average J 0 (F i) := by
  simp only [DSS.average, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem average_spin_mul (F : (V → Bool) → ℝ) :
    (∑ i ∈ I, DSS.average J 0 (fun σ => DSS.sgn (σ i) * F σ)) =
      DSS.average J 0 (fun σ => blockSpin I σ * F σ) := by
  simp only [blockSpin, Finset.sum_mul, average_sum]

private theorem average_pair_mul (F : (V → Bool) → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, DSS.average J 0 (fun σ =>
      DSS.sgn (σ i) * DSS.sgn (σ j) * F σ)) =
      DSS.average J 0 (fun σ => blockSpin I σ ^ 2 * F σ) := by
  simp only [sq, blockSpin, Finset.sum_mul, Finset.mul_sum, average_sum]
  rw [Finset.sum_comm]

theorem average_block_sq :
    DSS.average J 0 (fun σ => blockSpin I σ ^ 2) =
      ∑ i ∈ I, ∑ j ∈ I, DSS.correlation J 0 i j := by
  simpa only [DSS.correlation, mul_one] using (average_pair_mul J I (fun _ => 1)).symm

theorem average_block_fourth (hJ : ∀ i j, 0 ≤ J i j) :
    DSS.average J 0 (fun σ => blockSpin I σ ^ 4) ≤
      3 * (∑ i ∈ I, ∑ j ∈ I, DSS.correlation J 0 i j) ^ 2 := by
  let a := fun i => if i ∈ I then (1 : ℝ) else 0
  have ha : DSS.fieldEnergy a = blockSpin I := by
    funext σ
    simp [DSS.fieldEnergy, a, blockSpin, ite_mul]
  have hi (i j : V) := DSS.covariance_fieldEnergy_sq_le J hJ i j a
  simp only [ha] at hi
  have hs := Finset.sum_le_sum (s := I) fun i _ =>
    Finset.sum_le_sum (s := I) fun j _ => hi i j
  have he (i j : V) :
      DSS.average J 0 (fun σ => DSS.sgn (σ i) * DSS.sgn (σ j) *
        blockSpin I σ * blockSpin I σ) =
      DSS.average J 0 (fun σ => DSS.sgn (σ i) * DSS.sgn (σ j) * blockSpin I σ ^ 2) := by
    simp only [sq, mul_assoc]
  simp only [he, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hs
  rw [average_pair_mul J I (fun σ => blockSpin I σ ^ 2),
    average_spin_mul J I (blockSpin I)] at hs
  simp only [← sq, ← pow_mul, average_block_sq] at hs
  norm_num at hs
  linarith only [hs]

end UniqueCFT.Erasure
end

module

public import StressTensor.Reflection.Main
import Mathlib.Algebra.QuadraticDiscriminant

/-! Off-diagonal matrix coefficients detect nonzero reflected words. -/

@[expose] public section
noncomputable section
namespace StressTensor

open QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ} {K : MixedKernel}

theorem reflected_pairing_nonneg (hp : IsJointlyReflectionPositive K) (u : PositiveWord) :
    0 ≤ reflectedPairing K u u := by
  simpa only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul] using hp 1 ![u] ![1]

theorem reflected_pairing_sq_le (h : HasSeparatedLimit ν z ℓ K) (u v : PositiveWord) :
    reflectedPairing K u v ^ 2 ≤ reflectedPairing K u u * reflectedPairing K v v := by
  have hp (t : ℝ) : 0 ≤ reflectedPairing K u u * (t * t) +
      (2 * reflectedPairing K u v) * t + reflectedPairing K v v := by
    have H := jointly_reflection_positive h 2 ![u, v] ![t, 1]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      reflected_pairing_comm h v u] at H
    linarith only [H]
  have hd := discrim_le_zero hp
  rw [discrim] at hd
  linarith only [hd]

theorem reflected_pairing_pos (h : HasSeparatedLimit ν z ℓ K) {u v : PositiveWord}
    (huv : reflectedPairing K u v ≠ 0) : 0 < reflectedPairing K u u := by
  refine (reflected_pairing_nonneg (jointly_reflection_positive h) u).lt_of_ne ?_
  intro he
  have hp := (sq_pos_of_ne_zero huv).trans_le (reflected_pairing_sq_le h u v)
  rw [← he, zero_mul] at hp
  exact (lt_irrefl _) hp

end StressTensor
end

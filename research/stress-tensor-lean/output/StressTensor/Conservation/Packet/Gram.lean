module

public import StressTensor.Reflection.Main
import Mathlib.Algebra.QuadraticDiscriminant

/-! Cauchy–Schwarz for the unnormalized sum of signed stress
differences against an arbitrary positive-time word. -/

@[expose] public section
noncomputable section
namespace StressTensor.Conservation.Packet

open Filter QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ} {K : MixedKernel}

private theorem gram {J : Type} [Fintype J] (hp : IsJointlyReflectionPositive K)
    (w : J → PositiveWord) (c : J → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * reflectedPairing K (w i) (w j) := by
  let e := (Fintype.equivFin J).symm
  have he (f : J → ℝ) : (∑ i, f (e i)) = ∑ j, f j := e.sum_comp f
  rw [← he]
  refine (hp _ (w ∘ e) (c ∘ e)).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  exact he (fun j => c (e i) * c j * reflectedPairing K (w (e i)) (w j))

variable {I : Type} [Fintype I]

/-- Pair the sum of one-stress words with one arbitrary word. -/
def action (K : MixedKernel) (u : I → PositiveWord) (w : PositiveWord) : ℝ :=
  ∑ i, reflectedPairing K (u i) w

/-- Pair two sums of one-stress words. -/
def gramSum (K : MixedKernel) (u v : I → PositiveWord) : ℝ :=
  ∑ i, ∑ j, reflectedPairing K (u i) (v j)

theorem difference_sq_le (hl : HasSeparatedLimit ν z ℓ K)
    (u v : I → PositiveWord) (w : PositiveWord) :
    (action K u w - action K v w) ^ 2 ≤
      (gramSum K u u - gramSum K v u - (gramSum K u v - gramSum K v v)) *
        reflectedPairing K w w := by
  have hp (t : ℝ) : 0 ≤
      (gramSum K u u - gramSum K v u - (gramSum K u v - gramSum K v v)) * (t * t) +
      2 * (action K u w - action K v w) * t + reflectedPairing K w w := by
    let W : Option (I ⊕ I) → PositiveWord := fun a => a.elim w (Sum.elim u v)
    let c : Option (I ⊕ I) → ℝ := fun a => a.elim 1 (Sum.elim (fun _ => t) (fun _ => -t))
    have h := gram (jointly_reflection_positive hl) W c
    simp only [Fintype.sum_option, Fintype.sum_sum_type, W, c, Option.elim,
      Sum.elim_inl, Sum.elim_inr, one_mul, mul_one, neg_mul, mul_neg,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib,
      reflected_pairing_comm hl w (u _), reflected_pairing_comm hl w (v _)] at h
    unfold action gramSum
    linarith only [h]
  have hd := discrim_le_zero hp
  rw [discrim] at hd
  linarith only [hd]

/-- It is enough for the normalized difference to have zero limiting
reflection norm. No estimate on the degree of the test word enters. -/
theorem vanishing_of_gram (hl : HasSeparatedLimit ν z ℓ K)
    (u : ℝ → I → PositiveWord) (w : PositiveWord) {D : ℝ}
    (hD : Tendsto (fun t => (action K (u t) w - action K (u 0) w) / t)
      (𝓝[>] 0) (𝓝 D))
    (hG : Tendsto (fun t => (gramSum K (u t) (u t) - gramSum K (u 0) (u t) -
      (gramSum K (u t) (u 0) - gramSum K (u 0) (u 0))) / t ^ 2)
      (𝓝[>] 0) (𝓝 0)) : D = 0 := by
  have he := le_of_tendsto_of_tendsto (hD.pow 2) (hG.mul_const (reflectedPairing K w w))
    (Eventually.of_forall fun t => by
      simp only [div_pow, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (difference_sq_le hl (u t) (u 0) w) (sq_nonneg t))
  rw [zero_mul] at he
  exact sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _))

end StressTensor.Conservation.Packet
end

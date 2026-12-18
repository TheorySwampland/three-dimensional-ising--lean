module

public import UniqueCFT.Observation.Collision.Assembly
import Mathlib.Tactic.Ring

/-! Choose the patch radius before the velocity allowance. The cost per
label depends on the exponent and the dose, but not on the radius. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Posterior

open UniqueCFT.Observation.Collision

private theorem regime_identity (s : Regime) (C H : ℝ) (n : ℕ) :
    (H * s.constant C ^ n * Real.sqrt (n.factorial : ℝ) * s.target n)^2 =
      (H / s.l)^2 * (n.factorial : ℝ) * ((s.constant C * s.l ^ kappa s.γ)^2)^n := by
  rw [Regime.target, Real.rpow_sub s.pos, Real.rpow_one, Real.rpow_mul_natCast s.pos.le,
    pow_right_comm (s.constant C * s.l ^ kappa s.γ), mul_pow _ _ n,
    mul_pow, mul_pow _ (Real.sqrt _), Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

theorem small_regime {γ C : ℝ} (hγ : γ < 3 / 4) (hC : 1 ≤ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : Regime, s.γ = γ → s.l ≤ δ →
      ∀ H : ℝ, 0 < H → ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ,
      (H * s.constant C ^ n * Real.sqrt (n.factorial : ℝ) * s.target n)^2 ≤
        B * (n.factorial : ℝ) * (1 / 16 : ℝ)^n := by
  let s₀ : Regime := ⟨γ, 1, hγ, one_pos, le_rfl⟩
  let A := s₀.constant C
  have hA : 0 < A := mul_pos (mul_pos (by norm_num)
    (zero_lt_one.trans_le s₀.one_le_totalWeight)) (zero_lt_one.trans_le hC)
  have hk := kappa_pos hγ
  let δ := ((1 / 4 : ℝ) / A) ^ (kappa γ)⁻¹
  have hδ : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨δ, hδ, ?_⟩
  intro s hs hl H hH
  have he : s.constant C = A := by
    simp only [A, s₀, Regime.constant, Regime.totalWeight, hs]
  have hb : A * s.l ^ kappa γ ≤ 1 / 4 := by
    have hv := Real.rpow_le_rpow s.pos.le hl hk.le
    unfold δ at hv
    rw [Real.rpow_inv_rpow (by positivity) hk.ne'] at hv
    rw [mul_comm]
    exact (le_div_iff₀ hA).mp hv
  have hb' : (A * s.l ^ kappa γ)^2 ≤ 1 / 16 := by
    apply (pow_le_pow_left₀ (mul_nonneg hA.le (Real.rpow_nonneg s.pos.le _)) hb 2).trans_eq
    norm_num
  refine ⟨(H / s.l)^2, pow_pos (div_pos hH s.pos) _, fun n => ?_⟩
  rw [regime_identity, he, hs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hb' n)
    (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))

end StressTensor.Affine.Posterior
end

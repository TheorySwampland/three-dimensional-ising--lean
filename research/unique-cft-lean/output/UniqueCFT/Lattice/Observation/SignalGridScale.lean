module

public import UniqueCFT.Lattice.Observation.SignalGridStep
public import UniqueCFT.Lattice.Overlap.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scale arithmetic for the concrete dyadic predictors. The top block
is the largest power of two no larger than the observation scale. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gibbs

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Signal Overlap

theorem dyadicWidth_eq {n k : ℕ} (hk : k ≤ n) :
    dyadicWidth (n + 1) k = (2 : ℝ) ^ k / 2 ^ n := by
  unfold dyadicWidth
  rw [Nat.add_sub_cancel, div_pow, one_pow, pow_sub₀ _ (by norm_num : (2 : ℝ) ≠ 0) hk]
  field_simp

theorem grid_block_size {R D : ℝ} {n k : ℕ}
    (hD : 1 ≤ D) (hR : (2 : ℝ) ^ n ≤ R) (hk : k ≤ n) :
    ((2 ^ k : ℕ) : ℝ) ^ 3 ≤ D * R ^ 3 * dyadicWidth (n + 1) k ^ 3 := by
  have hR₀ : 0 < R := lt_of_lt_of_le (by positivity) hR
  have h₀ := dyadicWidth_pos (n + 1) k
  have hx : (2 : ℝ) ^ k ≤ R * dyadicWidth (n + 1) k := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hR h₀.le)
    rw [dyadicWidth_eq hk]
    exact (mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0)).symm.le
  push_cast
  refine (pow_le_pow_left₀ (by positivity) hx 3).trans ?_
  rw [mul_pow, mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hD

theorem grid_scale_ratio {R : ℝ} {n k : ℕ} (hR : (2 : ℝ) ^ n ≤ R)
    (hR' : R < (2 : ℝ) ^ (n + 1)) (hk : k ≤ n) :
    dyadicWidth (n + 1) k / 4 ≤ (2 : ℝ) ^ (k - 1) / R := by
  have hR₀ : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hk' : (2 : ℝ) ^ k ≤ 2 * 2 ^ (k - 1) := by
    cases k with
    | zero => norm_num
    | succ k => rw [Nat.add_sub_cancel, pow_succ, mul_comm]
  rw [dyadicWidth_eq hk, div_div, div_le_div_iff₀ (by positivity) hR₀]
  rw [pow_succ] at hR'
  exact (mul_le_mul hk' hR'.le hR₀.le (by positivity)).trans_eq (by ring)

/-- A single exponent below three quarters and one constant control both
the fine predictor layers and the uncentered terminal contribution. -/
theorem exists_grid_cost (ν : CriticalState) {C D d : ℝ}
    (hC : 0 < C) (hD : 0 < D) (hd : 0 < d) :
    ∃ γ M : ℝ, γ < 3 / 4 ∧ 0 < M ∧ ∀ (R : ℝ) (n : ℕ), (2 : ℝ) ^ n ≤ R →
      R < (2 : ℝ) ^ (n + 1) → ∀ k ≤ n,
        D * R ^ 3 * (d / varianceScale ν R) * gridEnvelope ν C k ^ 2 ≤
          M * dyadicWidth (n + 1) k ^ (-(2 * γ)) := by
  obtain ⟨p, A, hp, hp', hA, h⟩ := TwoPoint.axial_lower_power ν
  refine ⟨p / 2, D * d * C ^ 2 * A * 4 ^ p, by linarith, by positivity, ?_⟩
  intro R n hR hR' k hk
  let s := (2 : ℝ) ^ (k - 1)
  let x := dyadicWidth (n + 1) k
  have hx : 0 < x := dyadicWidth_pos _ _
  have hs : 1 ≤ s := one_le_pow₀ (by norm_num)
  have hsR : s ≤ R :=
    (pow_le_pow_right₀ (by norm_num) ((Nat.sub_le k 1).trans hk)).trans hR
  have hR₀ := zero_lt_one.trans_le (hs.trans hsR)
  have hG := axial_pos ν R
  have hG' := axial_pos ν s
  have hax : axialCorrelation ν ⌊s⌋₊ / axialCorrelation ν ⌊R⌋₊ ≤ A * (x / 4) ^ (-p) := by
    have hcomp := Real.rpow_le_rpow (show 0 ≤ x / 4 by positivity)
      (grid_scale_ratio hR hR' hk) (zero_lt_one.trans hp).le
    have he := (mul_le_mul_of_nonneg_right hcomp hG'.le).trans (h s R hs hsR)
    rw [Real.rpow_neg (by positivity : 0 ≤ x / 4), ← div_eq_mul_inv,
      div_le_div_iff₀ hG (by positivity)]
    rwa [mul_comm (axialCorrelation ν ⌊s⌋₊)]
  have hfloor : ⌊s⌋₊ = 2 ^ (k - 1) := by
    unfold s
    exact_mod_cast Nat.floor_natCast (R := ℝ) (2 ^ (k - 1))
  rw [show 2 * (p / 2) = p by ring]
  calc
    _ = D * d * C ^ 2 * (axialCorrelation ν ⌊s⌋₊ / axialCorrelation ν ⌊R⌋₊) := by
      rw [gridEnvelope, ← hfloor, mul_pow C, Real.sq_sqrt hG'.le, varianceScale]
      field_simp
    _ ≤ D * d * C ^ 2 * (A * (x / 4) ^ (-p)) := mul_le_mul_of_nonneg_left hax (by positivity)
    _ = _ := by
      rw [Real.div_rpow hx.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_inv_eq_mul]
      unfold x
      ring

end UniqueCFT.Observation.Gibbs
end

module

public import IsingI.Shell.Density
public import IsingI.Harnack.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniformly small wire bounds for separated blocks

The sliding infrared estimate gives a single dilation at which both
the interior-to-exterior estimate and the two-patch estimate are at
most one half. The resulting odds bound is linear in the wire bound.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI
open IsingI.BoxHit (density density_pos)

theorem odds_le_linear {d : ℝ} (h₀ : 0 ≤ d) (h : d ≤ 1 / 2) :
    ((1 + d) / (1 - d)) ^ 2 ≤ 1 + 16 * d := by
  have hden : (1 / 2 : ℝ) ≤ 1 - d := by linarith only [h]
  have hsq : (1 / 2 : ℝ) ^ 2 ≤ (1 - d) ^ 2 := pow_le_pow_left₀ (by norm_num) hden _
  rw [div_pow, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hsq)]
  linarith only [mul_le_mul_of_nonneg_left hsq h₀]

/-- At one fixed separation factor, the one-terminal estimate is small
uniformly over the two radii. -/
theorem exists_density_cost_le_half (ν : CriticalState) (C : ℝ) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ r R : ℕ, 0 < r → b * r ≤ R →
      C * Real.sqrt (density ν R / density ν r) ≤ 1 / 2 := by
  obtain ⟨A, hA, h⟩ := Shell.density_ratio ν
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * C ^ 2 * A)
  refine ⟨max 2 k, le_max_left _ _, ?_⟩
  intro r R hr hR
  have hrR : r ≤ R :=
    (Nat.le_mul_of_pos_left _ (show 0 < max 2 k by omega)).trans hR
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hr.trans_le hrR
  have ht : (k : ℝ) * r ≤ R := by
    exact_mod_cast (Nat.mul_le_mul_right r (le_max_right 2 k)).trans hR
  have hs : C ^ 2 * (A * ((r : ℝ) / R)) ≤ (1 / 2 : ℝ) ^ 2 := by
    field_simp
    linarith only [ht, mul_lt_mul_of_pos_right hk hr']
  have hsmall : density ν R / density ν r ≤ A * ((r : ℝ) / R) :=
    (div_le_iff₀ (density_pos ν hr)).mpr (h r R hr hrR)
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow, Real.sq_sqrt (div_nonneg (density_pos ν (hr.trans_le hrR)).le
    (density_pos ν hr).le)]
  exact (mul_le_mul_of_nonneg_left hsmall (sq_nonneg _)).trans hs

/-- At one fixed dilation the two-terminal estimate is small whenever
both terminal radii are small relative to the distance of their centers. -/
theorem exists_double_cost_le_half (ν : CriticalState) {C : ℝ} (hC : 0 < C) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ (D : Finset Site) (o p : Site) (s t : ℕ), 0 < s → 0 < t →
      b * s + b * t ≤ latticeRadius (p - o) →
      C / (Real.sqrt (density ν s) * Real.sqrt (density ν t)) * G D o p ≤ 1 / 2 := by
  obtain ⟨b, hb, h⟩ := exists_density_cost_le_half ν (max (27 * C) 1)
  refine ⟨b, hb, ?_⟩
  intro D o p s t hs ht hfar
  let R := latticeRadius (p - o)
  have hsR : b * s ≤ R := (Nat.le_add_right _ _).trans hfar
  have htR : b * t ≤ R := (Nat.le_add_left _ _).trans hfar
  have hR : 0 < R := lt_of_lt_of_le (Nat.mul_pos (by omega) hs) hsR
  have h₁ : 27 * C * Real.sqrt (density ν R / density ν s) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)).trans (h s R hs hsR)
  have h₂ : Real.sqrt (density ν R / density ν t) ≤ 1 := by
    have he := (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)).trans
      (h t R ht htR)
    linarith only [he]
  have hs' := density_pos ν hs
  have ht' := density_pos ν ht
  have hR' := density_pos ν hR
  calc
    _ ≤ C / (Real.sqrt (density ν s) * Real.sqrt (density ν t)) * (27 * density ν R) :=
      mul_le_mul_of_nonneg_left (Harnack.outside_upper ν D hR le_rfl) (by positivity)
    _ = 27 * C * Real.sqrt (density ν R / density ν s) *
        Real.sqrt (density ν R / density ν t) := by
      rw [Real.sqrt_div hR'.le, Real.sqrt_div hR'.le]
      field_simp
      rw [Real.sq_sqrt hR'.le]
    _ ≤ 1 / 2 := (mul_le_of_le_one_right (by positivity) h₂).trans h₁

end UniqueCFT.Mixing
end

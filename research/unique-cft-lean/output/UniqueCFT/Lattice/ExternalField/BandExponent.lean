module

public import UniqueCFT.Lattice.Wiring.Axial
public import UniqueCFT.Observation.Erasure.Holder
import UniqueCFT.Lattice.BubbleFinal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict power gain for the band estimate

The strict axial sliding bound is unconditional for the critical lattice.
Choose the moment order once so that the four Hölder losses use strictly
less than the gain over the exponent one half.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.BoxHit (density)
open Erasure

private theorem rate_loss {p : ℝ} (hp : 1 < p) :
    1 - rate p ^ 4 ≤ 4 / p := by
  have h₀ := (rate_pos hp).le
  have h₁ := (rate_lt_one hp).le
  have hs : 1 + rate p + rate p ^ 2 + rate p ^ 3 ≤ 4 := by
    linarith only [h₁, pow_le_one₀ h₀ h₁ (n := 2), pow_le_one₀ h₀ h₁ (n := 3)]
  calc
    _ = (1 - rate p) * (1 + rate p + rate p ^ 2 + rate p ^ 3) := by ring
    _ ≤ (1 - rate p) * 4 := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr h₁)
    _ = _ := by rw [rate]; ring

/-- The same exponents work for every aspect ratio, dose and choice of
arrays. The integer scale ratio `K` may include a rounding loss of two. -/
theorem exists_band_exponents (ν : CriticalState) :
    ∃ p α β A : ℝ, 1 < p ∧ 0 < β ∧ 0 < A ∧
      1 / 2 - α + 3 * (1 - rate p ^ 4) / 2 = -β ∧
      ∀ s R K : ℕ, 0 < s → s ≤ R → 0 < K → K * s ≤ 2 * R →
        Real.sqrt (density ν R / density ν s) ≤ A * (K : ℝ) ^ (-α) := by
  obtain ⟨B, hB, hratio⟩ := Wiring.exists_ratio_le_axial ν
  obtain ⟨α, _, C, hα, _, _, hC, hpower⟩ := TwoPoint.root_sliding_power ν
  obtain ⟨p, hp⟩ := exists_gt (max 1 (6 / (α - 1 / 2)))
  have hp' := (le_max_left _ _).trans_lt hp
  have hp₀ := zero_lt_one.trans hp'
  have hdiff : 0 < α - 1 / 2 := sub_pos.mpr hα
  have hsmall : 6 / p < α - 1 / 2 := by
    rw [div_lt_iff₀ hp₀, mul_comm]
    exact (div_lt_iff₀ hdiff).mp ((le_max_right _ _).trans_lt hp)
  let β := α - 1 / 2 - 3 * (1 - rate p ^ 4) / 2
  have hβ : 0 < β := by
    unfold β
    rw [show (6 : ℝ) / p = 3 * (4 / p) / 2 by ring] at hsmall
    linarith only [hsmall, rate_loss hp']
  refine ⟨p, α, β, B * C * (2 : ℝ) ^ α, hp', hβ, by positivity, by unfold β; ring, ?_⟩
  intro s R K hs hsR hK hscale
  have hR := hs.trans_le hsR
  have hu := (hpower s R (by exact_mod_cast hs) (by exact_mod_cast hsR)).2
  rw [Nat.floor_natCast, Nat.floor_natCast] at hu
  have hdiv : (s : ℝ) / R ≤ 2 / (K : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm (s : ℝ)]
    exact_mod_cast hscale
  calc
    _ ≤ B * (C * ((s : ℝ) / R) ^ α) :=
      (hratio s R hs hR).trans (mul_le_mul_of_nonneg_left hu hB.le)
    _ ≤ B * (C * (2 / (K : ℝ)) ^ α) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hdiv (by linarith only [hα]))
        hC.le) hB.le
    _ = _ := by
      rw [Real.div_rpow (by norm_num) (by positivity), Real.rpow_neg (by positivity)]
      ring

end UniqueCFT.Mixing
end

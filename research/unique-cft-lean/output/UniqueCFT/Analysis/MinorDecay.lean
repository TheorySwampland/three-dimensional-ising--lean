module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Iterating a second-minor bound. The factor one half in each
composition is the only contraction needed to obtain a positive power.
The concluding shell can have any aspect ratio above the threshold. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

theorem minor_decay {P : ℕ → ℕ → ℝ → Prop} {b : ℕ} (hb : 2 ≤ b)
    (hmono : ∀ {r R : ℕ}, 0 < r → b * r ≤ R → ∀ {C : ℝ}, 1 ≤ C → P r R 1 → P r R C)
    (hbase : ∀ {r R : ℕ}, 0 < r → b * r ≤ R → P r R 1)
    (hstep : ∀ {r R : ℕ}, 0 < r → b * (b * r) ≤ R →
      ∀ {C : ℝ}, P (b * r) R C → P r R (C / 2)) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ {r R : ℕ}, 0 < r → b * r ≤ R →
      P r R (4 * ((r : ℝ) / R) ^ ζ) := by
  have hbn : 1 < b := by omega
  have hb' : 1 < (b : ℝ) := by exact_mod_cast hbn
  have hbp : 0 < (b : ℝ) := zero_lt_one.trans hb'
  let ζ := Real.log 2 / Real.log b
  have hp : 0 < ζ := div_pos (Real.log_pos (by norm_num)) (Real.log_pos hb')
  have he : (b : ℝ) ^ ζ = 2 := by
    rw [Real.rpow_def_of_pos hbp, show (Real.log b * ζ) = Real.log 2 from
      mul_div_cancel₀ _ (Real.log_pos hb').ne', Real.exp_log (by norm_num)]
  refine ⟨ζ, hp, ?_⟩
  intro r R hr hR
  have hiter (n : ℕ) : ∀ t : ℕ, R - t = n → 0 < t → b * t ≤ R →
      P t R (4 * ((t : ℝ) / R) ^ ζ) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro t hn ht hRt
      have hbt : t < b * t := lt_mul_of_one_lt_left ht hbn
      have hR0 : 0 < R := ht.trans_le (hbt.le.trans hRt)
      have hq : 0 ≤ (t : ℝ) / R := by positivity
      by_cases hcut : b * (b * t) ≤ R
      · have hx := hstep ht hcut (ih (R - b * t) (by omega) _ rfl (ht.trans hbt) hcut)
        rw [Nat.cast_mul, mul_div_assoc (b : ℝ) (t : ℝ) (R : ℝ), Real.mul_rpow hbp.le hq, he,
          show 4 * (2 * ((t : ℝ) / R) ^ ζ) / 2 = 4 * ((t : ℝ) / R) ^ ζ by ring] at hx
        exact hx
      · refine hmono ht hRt ?_ (hbase ht hRt)
        have hq' : 1 ≤ ((b : ℝ) * b) * (t / (R : ℝ)) := by
          rw [← mul_div_assoc, one_le_div (by positivity), mul_assoc]
          exact_mod_cast (not_le.mp hcut).le
        have hh := Real.one_le_rpow hq' hp.le
        rw [Real.mul_rpow (by positivity) hq, Real.mul_rpow hbp.le hbp.le, he,
          show (2 : ℝ) * 2 = 4 by norm_num] at hh
        exact hh
  exact hiter _ r rfl hr hR

end UniqueCFT
end

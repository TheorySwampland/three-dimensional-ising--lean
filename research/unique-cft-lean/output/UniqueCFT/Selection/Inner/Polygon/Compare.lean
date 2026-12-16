module

public import UniqueCFT.Selection.Inner.Retained
public import UniqueCFT.Entropy.Inner.Test
import Mathlib.Tactic.Linarith

/-! Pointwise decomposition of the unit test and of the discarded
mask at any intermediate aperture. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology

open UniqueCFT.Entropy.Sweep.Inner

variable {p σ ε c θ : ℝ}

theorem powerTest (p : ℝ) : AngleTest (powerCut p 1) where
  measurable := ((measurable_id.div_const (1 : ℝ)).pow_const p).min measurable_const
  bounds _ hθ := ⟨powerCut_nonneg p zero_lt_one hθ, min_le_right _ _⟩

theorem retainedTest (hp : 0 ≤ p) (hε : 0 < ε) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    AngleTest (retainedCut p ε c) :=
  ⟨measurable_retainedCut _ _ _, fun _ hθ => retainedCut_bounds hp hε hθ hc hc'⟩

theorem unit_le_tip_add_power (hp : 0 ≤ p) (hσ : 0 < σ) (hσ' : σ ≤ 1)
    (hθ : 0 ≤ θ) : 1 ≤ tipWeight σ θ + σ ^ (-p) * powerCut p 1 θ := by
  rcases lt_or_ge θ σ with ht | ht
  · rw [tipWeight, indicator_of_mem (show θ ∈ Iio σ from ht)]
    exact le_add_of_nonneg_right (mul_nonneg (rpow_nonneg hσ.le _)
      (powerCut_nonneg p zero_lt_one hθ))
  rw [tipWeight, indicator_of_notMem (show θ ∉ Iio σ from ht.not_gt), zero_add,
    rpow_neg hσ.le, ← div_eq_inv_mul, one_le_div (rpow_pos_of_pos hσ p), powerCut, div_one]
  exact le_min (rpow_le_rpow hσ.le ht hp) (rpow_le_one hσ.le hσ' hp)

theorem discarded_le_tip_add (hp : 0 ≤ p) (hε : 0 < ε) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hσ : 0 < σ) (hθ : 0 ≤ θ) :
    1 - retainedCut p ε c θ ≤ tipWeight σ θ + ε / σ * 1 := by
  have h := sub_le_self 1 (retainedCut_bounds hp hε hθ hc hc').1
  rw [mul_one]
  rcases lt_or_ge θ σ with ht | ht
  · rw [tipWeight, indicator_of_mem (show θ ∈ Iio σ from ht)]
    exact h.trans (le_add_of_nonneg_right (div_pos hε hσ).le)
  rw [tipWeight, indicator_of_notMem (show θ ∉ Iio σ from ht.not_gt), zero_add]
  rcases le_total σ ε with he | he
  · exact h.trans ((one_le_div hσ).mpr he)
  rw [retainedCut_large hp hε (he.trans ht), sub_sub_cancel]
  exact (mul_le_of_le_one_left (div_pos hε (hσ.trans_le ht)).le hc').trans
    (div_le_div_of_nonneg_left hε.le hσ ht)

end UniqueCFT.Selection.FiniteArm
end

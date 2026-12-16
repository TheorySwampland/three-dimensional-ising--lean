module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitProjectionLoss
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each cut uses the total absolute flow for its entropy reference.
The main term only needs the smaller signed flow. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset Real

variable {J : Type*} [Fintype J] {g f c : J → ℝ} {M : ℝ}

theorem projection_row (hg : ∀ j, |g j| ≤ f j) (hc : ∀ j, 0 ≤ c j)
    (hs : ∑ j, c j = 1) (hz : ∀ j, c j = 0 → f j = 0)
    (hw : 0 ≤ ∑ j, g j) (hM : 0 < M) :
    (∑ j, g j) * log ((∑ j, g j)/M) - 2*(∑ j, f j) -
      log_loss g (fun j => max (-g j) 0) c (∑ j, f j) ≤
    ∑ j, g j * log (f j/(c j*M)) := by
  let D := ∑ j, f j
  have hD (j) : 0 ≤ f j := (abs_nonneg _).trans (hg j)
  have hn (j) : f j ≤ D := single_le_sum (f := f) (fun i _ => hD i) (mem_univ j)
  have hh : (∑ j, g j) ≤ D := sum_le_sum fun j _ => (le_abs_self _).trans (hg j)
  have ht : (∑ j, g j) * log ((∑ j, g j)/M) ≤ (∑ j, g j) * log (D/M) := by
    rcases hw.eq_or_lt with h|h
    · rw [←h,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (log_le_log (div_pos h hM)
      (div_le_div_of_nonneg_right hh hM.le)) hw
  have he (j) : g j * log (f j/(c j*M)) =
      g j * log (D/M) + g j * log (f j/(c j*D)) := by
    by_cases hj : g j = 0
    · rw [hj,zero_mul,zero_mul,zero_mul,add_zero]
    have hf := (abs_pos.mpr hj).trans_le (hg j)
    have hd := hf.trans_le (hn j)
    have hc' : c j ≠ 0 := fun h => hf.ne' (hz j h)
    rw [log_div hf.ne' (mul_ne_zero hc' hM.ne'),log_mul hc' hM.ne',
      log_div hd.ne' hM.ne',log_div hf.ne' (mul_ne_zero hc' hd.ne'),log_mul hc' hd.ne']
    ring
  simp only [he,sum_add_distrib,←sum_mul]
  have h₁ := projection_entropy_scalar hg hc hs (hw.trans hh)
  change _ * _ - 2*D - log_loss _ _ _ D ≤ _ * _ + _ 
  linarith only [h₁,ht]

theorem projection_row_unscaled
    (hg : ∀ j, |g j| ≤ f j) (hc : ∀ j, 0 ≤ c j)
    (hs : ∑ j, c j = 1) (hz : ∀ j, c j = 0 → f j = 0)
    (hw : 0 ≤ ∑ j, g j) :
    (∑ j, g j) * log (∑ j, g j) - 2*(∑ j, f j) -
      log_loss g (fun j => max (-g j) 0) c (∑ j, f j) ≤
    ∑ j, g j * log (f j/c j) := by
  simpa only [mul_one,div_one] using projection_row hg hc hs hz hw (M := 1) one_pos

end UniqueCFT.Rigidity.Velocity.Circuit
end

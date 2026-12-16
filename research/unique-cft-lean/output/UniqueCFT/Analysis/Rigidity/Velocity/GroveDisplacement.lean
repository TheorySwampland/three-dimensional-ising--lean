module

public import UniqueCFT.Analysis.Rigidity.Velocity.LogNormalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! The sum of the prescribed logarithmic translations along a
branch differs from its first-scale affine model by at most a
constant times the first radius. A pair of leaves can therefore be
compared at the scale of their first split. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Grove

open LogBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y p t A B : E} {q r : ℝ}

theorem next_offset (hr : 0 < r) (hq : 0 < q) (hq' : q ≤ 1/4)
    (hy : ‖y-x‖ ≤ 5*r) (hp : ‖p-y‖ ≤ 10*(q*r))
    (ha : ‖A-(-Real.log (q*r)) • (p-y)‖ ≤ 20*(q*r)) :
    ‖p-x‖ ≤ 10*r ∧ ‖A+(-Real.log r) • (y-x) - (-Real.log r) • (p-x)‖ ≤ 20*r := by
  have hq₁ : q*r ≤ r/4 := by linarith only [mul_le_mul_of_nonneg_right hq' hr.le]
  have hq₂ : q*r ≤ r := by linarith only [hq₁,hr]
  have hu := mul_pos hq hr
  have hd := sub_nonneg.mpr (Real.log_le_log hu hq₂)
  refine ⟨(norm_sub_le_norm_sub_add_norm_sub p y x).trans ?_,?_⟩
  · linarith only [hy,hp,hq₁,hr]
  rw [show A+(-Real.log r) • (y-x) - (-Real.log r) • (p-x) =
      A-(-Real.log (q*r)) • (p-y) + (Real.log r-Real.log (q*r)) • (p-y) by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul_of_nonneg hd]
  linarith only [ha,mul_le_mul_of_nonneg_left hp hd,log_gap hu hq₂,hq₂]

private theorem log_bound {d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) (h : d ≤ 20*r) :
    |Real.log d-Real.log r| * d ≤ 400*r := by
  rcases hd.eq_or_lt with he|he
  · rw [← he,mul_zero]
    positivity
  rcases le_total d r with h₁|h₁
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log he h₁)),neg_sub]
    linarith only [log_gap he h₁,he,hr]
  have hl := sub_nonneg.mpr (Real.log_le_log hr h₁)
  rw [abs_of_nonneg hl]
  linarith only [log_gap hr h₁,mul_le_mul_of_nonneg_left h hl,h,hr]

theorem pair_offset (hr : 0 < r) (hp : ‖p-x‖ ≤ 10*r) (ht : ‖t-x‖ ≤ 10*r)
    (ha : ‖A-(-Real.log r) • (p-x)‖ ≤ 20*r)
    (hb : ‖B-(-Real.log r) • (t-x)‖ ≤ 20*r) :
    ‖p-t‖ ≤ 20*r ∧ ‖A-B-frequency (p-t) • (p-t)‖ ≤ 500*r := by
  have hd : ‖p-t‖ ≤ 20*r := by
    have hh := norm_sub_le_norm_sub_add_norm_sub p x t
    rw [norm_sub_rev x t] at hh
    linarith only [hh,hp,ht]
  refine ⟨hd,?_⟩
  rw [frequency,show A-B-(-Real.log ‖p-t‖) • (p-t) =
      ((A-(-Real.log r) • (p-x))-(B-(-Real.log r) • (t-x))) +
        (Real.log ‖p-t‖-Real.log r) • (p-t) by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  exact (add_le_add ((norm_sub_le _ _).trans (add_le_add ha hb))
    (log_bound hr (norm_nonneg _) hd)).trans (by linarith only [hr])

end UniqueCFT.Rigidity.Velocity.Grove
end

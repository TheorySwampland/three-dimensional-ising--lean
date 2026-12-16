module

public import UniqueCFT.Lattice.Report.Null.PowerRate
public import UniqueCFT.Lattice.Report.Null.Resampling.Action
public import UniqueCFT.Analysis.Rigidity.Profile.Gap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Transport from energy three to a strictly higher energy is
exponentially contracting, even after including all nilpotent
corrections from the finite coefficient algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open Null Filter Real
open Rigidity.Profile (base_one)
open scoped Topology

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {b p q : ℕ} {e : ℝ} {T : X ≃L[ℝ] X} {C : Z ≃L[ℝ] Z}

theorem interior_power (hb : 2 ≤ b) (he : 3 < e)
    (ht : PowerEstimate b p 3 T) (hc : PowerEstimate b q e C) :
    ∃ a K : ℝ, 0 < a ∧ a < 1 ∧ 0 ≤ K ∧ ∀ n : ℕ,
      ‖C.toContinuousLinearMap^n‖ * ‖T.symm.toContinuousLinearMap^n‖ ≤ K * a^n := by
  obtain ⟨U,hU,hu⟩ := ht
  obtain ⟨V,hV,hv⟩ := hc
  let r := exp (-log b * e) * (exp (-log b * 3))⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := by
    rw [show r = exp (-log b * (e-3)) by
      unfold r
      rw [← Real.exp_neg,← Real.exp_add]
      congr 1
      ring,Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.log_pos (base_one hb))) (sub_pos.mpr he)
  obtain ⟨a,ha,ha'⟩ := exists_between hr'
  have h₀ := hr.trans ha
  obtain ⟨D,hD,h⟩ := Resampling.geometric_control
    (div_nonneg hr.le h₀.le) ((div_lt_one h₀).mpr ha) (q+p)
  refine ⟨a,V*U*D,h₀,ha',by positivity,fun n => ?_⟩
  refine (mul_le_mul (hv n).1 (hu n).2 (norm_nonneg _) (by positivity)).trans ?_
  have hm := h 0 n (by simp)
  rw [Nat.sub_zero,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)] at hm
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hm
    (mul_nonneg hV.le hU.le)).trans_eq (mul_assoc _ _ _).symm)
  unfold r
  rw [pow_add,mul_pow]
  ring

end UniqueCFT.Report.Arc.Far
end

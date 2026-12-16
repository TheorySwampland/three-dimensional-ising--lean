module

public import UniqueCFT.Analysis.Rigidity.Velocity.LogRadius
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common logarithmic formula for all chords, without a restriction
on the ratio of the vertex radii. The frequency is normalized at the
farther endpoint. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.LogBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v x y : E} {C ε : ℝ}

private theorem ordered_residual (hC : 0 ≤ C) (hxy : ‖x‖ ≤ ‖y‖)
    (hy : 0 < ‖y‖ → Deep C ε ‖y‖)
    (hu : ‖u-frequency x • x‖ ≤ C*‖x‖)
    (he : ‖v-u-frequency (y-x) • (y-x)‖ ≤ C*‖y-x‖) :
    ‖normalize y v-normalize x u-(Real.log ‖y-x‖/Real.log ‖y‖) • (y-x)‖ ≤ ε*‖y-x‖ := by
  by_cases h : ‖y‖ = 0
  · have hx := norm_eq_zero.mp ((hxy.trans h.le).antisymm (norm_nonneg x))
    have hy' := norm_eq_zero.mp h
    simp [hx,hy',normalize,frequency]
  have hd := hy (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))
  have hs : 0 < frequency y := hd.speed
  have hc := change hC hxy hd.small hu
  have hr : Real.log ‖y-x‖/Real.log ‖y‖ = (frequency y)⁻¹ * frequency (y-x) := by
    unfold frequency
    rw [div_eq_mul_inv,inv_neg,neg_mul_neg,mul_comm]
  rw [hr,← smul_smul,
    show normalize y v-normalize x u-(frequency y)⁻¹ • frequency (y-x) • (y-x) =
      (frequency y)⁻¹ • ((v-u-frequency (y-x) • (y-x))+(u-frequency y • normalize x u)) by
      rw [smul_add,smul_sub _ u (frequency y • normalize x u),inv_smul_smul₀ hs.ne']
      unfold normalize
      module,
    norm_smul_of_nonneg (inv_nonneg.mpr hs.le),inv_mul_le_iff₀ hs]
  refine (norm_add_le _ _).trans ?_
  change _ ≤ (-Real.log ‖y‖)*(ε*‖y-x‖)
  linarith only [he,hc,mul_le_mul_of_nonneg_right hd.room (norm_nonneg (y-x)),norm_nonneg (y-x)]

theorem residual (hC : 0 ≤ C) (hx : 0 < ‖x‖ → Deep C ε ‖x‖)
    (hy : 0 < ‖y‖ → Deep C ε ‖y‖)
    (hu : ‖u-frequency x • x‖ ≤ C*‖x‖) (hv : ‖v-frequency y • y‖ ≤ C*‖y‖)
    (he : ‖v-u-frequency (y-x) • (y-x)‖ ≤ C*‖y-x‖) :
    ‖normalize y v-normalize x u-
      (Real.log ‖y-x‖/Real.log (max ‖x‖ ‖y‖)) • (y-x)‖ ≤ ε*‖y-x‖ := by
  rcases le_total ‖x‖ ‖y‖ with h|h
  · rw [max_eq_right h]
    exact ordered_residual hC h hy hu he
  rw [max_eq_left h,← neg_sub x y,norm_neg,← neg_sub (normalize x u) (normalize y v),
    smul_neg,neg_sub_neg, norm_sub_rev]
  refine ordered_residual hC h hx hv ?_
  rw [← neg_sub y x,norm_neg,← neg_sub v u,smul_neg,
    show frequency (-(y-x)) = frequency (y-x) by unfold frequency; rw [norm_neg],neg_sub_neg,norm_sub_rev]
  exact he

end UniqueCFT.Rigidity.Velocity.LogBound
end

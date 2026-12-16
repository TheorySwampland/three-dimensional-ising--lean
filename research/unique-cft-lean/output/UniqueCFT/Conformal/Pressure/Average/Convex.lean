module

public import UniqueCFT.Conformal.Pressure.Average.Energy
import Mathlib.Tactic.Linarith

/-! Averaging a unitary orbit cannot increase its positive-generator form.
This uses the supporting affine functional for each finite heat loss. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Diamond.Domain Geometry.Wedge Filter Set MeasureTheory Complex
open scoped InnerProductSpace ENNReal Topology Interval

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : TubeAxis H} {U : Flow (Motion H)} {r : ℝ}
    (h : ∀ t : ℝ, ∀ x, A.act t x = U t x)
include h

theorem loss_motion {u : ℝ} (hu : 0 ≤ u) (x : H) (t : ℝ) :
    loss A (U t x) u = loss A x u := by
  rw [loss, heat_commute h hu, (U t).inner_map_map, (U t).norm_map, loss]

theorem loss_linear {u : ℝ} (hu : 0 ≤ u) (x y : H) :
    (⟪x-heat A u x,y⟫_ℂ).re ≤ (loss A x u + loss A y u) / 2 := by
  have hp := loss_nonneg h (x-y) hu
  have hs : (⟪y,heat A u x⟫_ℂ).re = (⟪heat A u x,y⟫_ℂ).re :=
    inner_re_symm (𝕜 := ℂ) _ _
  rw [loss, norm_sub_sq (𝕜 := ℂ), map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
    sub_re, sub_re, sub_re, hs, heat_inner h hu x y] at hp
  change 0 ≤ ‖x‖^2 - 2 * (⟪x,y⟫_ℂ).re + ‖y‖^2 - _ at hp
  rw [inner_sub_left, sub_re, loss, loss]
  linarith only [hp]

variable [CompleteSpace H]

theorem loss_average_le (hr : 0 < r) (v : H) {u : ℝ} (hu : 0 ≤ u) :
    loss A (average U r v) u ≤ loss A v u := by
  let x := average U r v
  let L : H →L[ℝ] ℝ := reCLM.comp ((innerSL ℂ (x - heat A u x)).restrictScalars ℝ)
  have he : L x = loss A x u := by
    change (⟪x-heat A u x,x⟫_ℂ).re = _
    rw [inner_sub_left, sub_re, ← heat_inner h hu, loss,
      show (⟪x,x⟫_ℂ).re = ‖x‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _]
  have hb : (∫ t in (0 : ℝ)..r, L (U t v)) ≤
      ∫ _t in (0 : ℝ)..r, (loss A x u + loss A v u) / 2 := by
    apply intervalIntegral.integral_mono_on hr.le
      ((L.continuous.comp (continuous_orbit h v)).intervalIntegrable _ _)
      intervalIntegrable_const
    intro t _
    exact (loss_linear h hu x (U t v)).trans_eq
      (by rw [loss_motion h hu])
  rw [L.intervalIntegral_comp_comm ((continuous_orbit h v).intervalIntegrable _ _),
      ← mul_average hr, map_smul, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, smul_eq_mul] at hb
  have hs : L x ≤ (loss A x u + loss A v u) / 2 := le_of_mul_le_mul_left hb hr
  rw [he] at hs
  change loss A x u ≤ loss A v u
  linarith only [hs]

theorem cost_average_le (hr : 0 < r) (v : H) : cost A (average U r v) ≤ cost A v := by
  apply iSup_le
  intro u
  apply iSup_le
  intro hu
  exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (loss_average_le h hr v hu.le) hu.le)).trans (rate_le_cost A v hu)

end UniqueCFT.Entropy.Pressure
end

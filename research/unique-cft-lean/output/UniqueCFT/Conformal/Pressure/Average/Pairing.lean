module

public import UniqueCFT.Conformal.Pressure.Average.Limit
import Mathlib.Tactic.FieldSimp

/-! First variation of the heat matrix element for an interval average. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Diamond.Domain Geometry.Wedge Filter Set MeasureTheory Complex
open scoped InnerProductSpace ENNReal Topology Interval

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : TubeAxis H} {U : Flow (Motion H)} {r : ℝ}
    (h : ∀ t : ℝ, ∀ x, A.act t x = U t x)
include h

variable [CompleteSpace H]

theorem average_heat_loss (hr : 0 < r) {u : ℝ} (hu : 0 < u) (v : H) :
    loss A (average U r v) u / u =
      r⁻¹ * (⟪average U r v,u⁻¹ • ∫ t in (0 : ℝ)..u, heat A t (U r v - v)⟫_ℂ).im := by
  let x := average U r v
  let y := ∫ t in (0 : ℝ)..u, heat A t (U r v - v)
  have he : (r : ℂ) • (heat A u x - x) = I • y := heat_rectangle h hr hu v
  have hh := congrArg (fun z => (⟪x,z⟫_ℂ).re) he
  simp only [inner_smul_right, inner_sub_right, mul_re, ofReal_re, ofReal_im, sub_re,
    show (⟪x,x⟫_ℂ).re = ‖x‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _, I_re, I_im,
    zero_mul, one_mul, sub_zero, zero_sub] at hh
  change (‖x‖^2 - (⟪x,heat A u x⟫_ℂ).re) / u = r⁻¹ * (⟪x,((u⁻¹ : ℝ) : ℂ) • y⟫_ℂ).im
  simp only [inner_smul_right, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
  field_simp
  linarith only [hh]

theorem average_loss_tendsto (hr : 0 < r) (v : H) :
    Tendsto (fun u => loss A (average U r v) u / u) (𝓝[>] 0)
      (𝓝 (r⁻¹ * (⟪average U r v,U r v - v⟫_ℂ).im)) := by
  have hp := heat_average_tendsto h (U r v-v)
  refine Tendsto.congr' ?_
    ((continuous_im.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := average U r v)).inner hp)).const_mul r⁻¹)
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (average_heat_loss h hr hu v).symm

end UniqueCFT.Entropy.Pressure
end

module

public import UniqueCFT.Conformal.Pressure.DisplacementForm
public import UniqueCFT.Conformal.Pressure.Average.Limit
import Mathlib.Tactic.FieldSimp

/-! The mixed imaginary part of the heat loss, with the orbit average
in its second slot, converges to the real displacement quotient. This
uses the Cauchy rectangle, even when the vector is outside the
generator domain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Displacement

open Diamond.Domain Geometry.Wedge Complex Filter MeasureTheory
open scoped InnerProductSpace ENNReal Topology Interval

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : TubeAxis H} {U : Flow (Motion H)}
    (h : ∀ t : ℝ, ∀ x, A.act t x = U t x) {t : ℝ}

include h

theorem cross_average (ht : 0 < t) {u : ℝ} (hu : 0 < u) (v : H) :
    cross A v (average U t v) u =
      -2 * (⟪v, u⁻¹ • ∫ r : ℝ in 0..u, heat A r (U t v - v)⟫_ℂ).re / t := by
  let x := average U t v
  let y := ∫ r : ℝ in 0..u, heat A r (U t v - v)
  have he : (t : ℂ) • (heat A u x - x) = I • y := heat_rectangle h ht hu v
  have hh := congrArg (fun z => (⟪v,z⟫_ℂ).im) he
  rw [inner_smul_right, inner_smul_right, ← neg_sub, inner_neg_right, mul_im, mul_im,
    ofReal_re, ofReal_im, neg_im, I_re, I_im, zero_mul, zero_mul, add_zero, zero_add, one_mul] at hh
  change 2 * (⟪v, x - heat A u x⟫_ℂ).im / u =
    -2 * (⟪v, ((u⁻¹ : ℝ) : ℂ) • y⟫_ℂ).re / t
  simp only [inner_smul_right, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  field_simp
  linarith only [hh]

theorem cross_limit (ht : 0 < t) (v : H) :
    Tendsto (cross A v (average U t v)) (𝓝[>] 0) (𝓝 (‖U t v - v‖ ^ 2 / t)) := by
  have he : ‖U t v - v‖ ^ 2 = -2 * (⟪v, U t v - v⟫_ℂ).re := by
    rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), (U t).norm_map, inner_sub_right, sub_re,
      show (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _]
    change ‖v‖ ^ 2 - 2 * (⟪v, U t v⟫_ℂ).re + ‖v‖ ^ 2 = _
    ring
  rw [he]
  have hlim := heat_average_tendsto h (U t v - v)
  refine Tendsto.congr' ?_ (((continuous_re.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := v)).inner hlim)).const_mul (-2)).div_const t)
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (cross_average h ht hu v).symm

omit [CompleteSpace H] in
theorem diagonal_limit {v : H} (hv : cost A v ≠ ⊤) :
    Tendsto (fun u => loss A (v + v) u / u) (𝓝[>] 0) (𝓝 (4 * (cost A v).toReal)) := by
  refine ((real_rate_limit h hv).const_mul 4).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [loss_diagonal h (show 0 < u from hu).le, mul_div_assoc]

omit h [CompleteSpace H] in
theorem loss_continuous (A : TubeAxis H) (s : ℝ) : Continuous (fun v => loss A v s) :=
  (continuous_norm.pow 2).sub (continuous_re.comp (continuous_id.inner (heat A s).continuous))

theorem sum_limit (v : H) (s : ℝ) :
    Tendsto (fun t => loss A (v + average U t v) s / s) (𝓝[>] 0)
      (𝓝 (loss A (v + v) s / s)) :=
  ((loss_continuous A s).continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := v)).add (average_tendsto h v))).div_const s

end UniqueCFT.Entropy.Pressure.Displacement
end

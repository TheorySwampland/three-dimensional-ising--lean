module

public import UniqueCFT.Field.GNS.Mixed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Strong differentiation of a smooth real parameter family of
Schwartz tests. Each seminorm reduces to order zero by commuting
one spatial derivative at a time. The order-zero bound follows from
the elementary mean value estimate along the parameter segment. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Filter Set
open scoped Topology ContDiff

variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : ℝ → SchwartzMap V E}

private theorem quotient_zero (hd : ∀ t x, HasDerivAt (fun s => u s x) (v t x) t)
    (hc : ContinuousAt v 0) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      SchwartzMap.seminorm ℝ k 0 (t⁻¹ • (u t - u 0) - v 0) < ε := by
  have he : ∀ᶠ s in 𝓝 (0 : ℝ), SchwartzMap.seminorm ℝ k 0 (v s - v 0) < ε/2 :=
    ((schwartz_withSeminorms ℝ V E).tendsto_nhds _ _).mp hc.tendsto (k,0) _ (half_pos hε)
  obtain ⟨δ, hδ, hh⟩ := Metric.mem_nhds_iff.mp he
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ)]
    with t (ht : t ≠ 0) ht'
  rw [dist_zero_right] at ht'
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k 0 _ (half_pos hε).le ?_)
    (half_lt_self hε)
  intro x
  let g := fun s : ℝ => ‖x‖^k • (t⁻¹ • (u (s*t) x - u 0 x) - s • v 0 x)
  have hg (s : ℝ) : HasDerivAt g (‖x‖^k • (v (s*t) x - v 0 x)) s := by
    have hs : HasDerivAt (fun r : ℝ => r*t) t s := by simpa using (hasDerivAt_id' s).mul_const t
    have hx := (hd (s*t) x).scomp s hs
    have hv := (hasDerivAt_id' s).smul_const (v 0 x)
    have ha := ((((hx.sub_const (u 0 x)).const_smul t⁻¹).sub hv).const_smul (‖x‖^k))
    simpa only [inv_smul_smul₀ ht, one_smul] using! ha
  have hb (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖deriv g s‖ ≤ ε / 2 := by
    have hin : s*t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt ht'
    have hr : SchwartzMap.seminorm ℝ k 0 (v (s*t) - v 0) < ε / 2 := hh hin
    rw [(hg s).deriv, norm_smul, Real.norm_of_nonneg (by positivity)]
    simpa only [norm_iteratedFDeriv_zero, sub_apply] using
      ((SchwartzMap.le_seminorm ℝ k 0 (v (s*t) - v 0) x).trans hr.le)
  have hm := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hg t).differentiableAt) hb (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one)
  simpa only [g, one_mul, zero_mul, sub_self, smul_zero, zero_smul, one_smul, sub_zero,
    norm_one, mul_one, norm_smul (‖x‖^k), Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖^k),
    norm_iteratedFDeriv_zero, smul_apply, sub_apply] using hm

private theorem quotient_seminorm
    (hu : ContDiff ℝ ∞ (fun p : ℝ × V => u p.1 p.2))
    (hd : ∀ t x, HasDerivAt (fun s => u s x) (v t x) t)
    (hc : ContinuousAt v 0) (k n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      SchwartzMap.seminorm ℝ k n (t⁻¹ • (u t - u 0) - v 0) < ε := by
  induction n generalizing E with
  | zero => exact quotient_zero hd hc k hε
  | succ n ih =>
    let T := SchwartzMap.fderivCLM ℝ V E
    have ht := ih (u := T ∘ u) (v := T ∘ v) (smooth_slice_fderiv hu)
      (hasDerivAt_slice_fderiv hu hd) (T.continuous.continuousAt.comp hc)
    filter_upwards [ht] with t h
    have he : SchwartzMap.seminorm ℝ k n (T (t⁻¹ • (u t - u 0) - v 0)) < ε := by
      simpa only [map_sub, map_smul, Function.comp_apply] using h
    refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound _ _ _ _ (apply_nonneg _ _) ?_) he
    intro x
    rw [← norm_iteratedFDeriv_fderiv]
    exact SchwartzMap.le_seminorm ℝ k n (T (t⁻¹ • (u t - u 0) - v 0)) x

/-- The pointwise derivative, continuous as a translated Schwartz test,
is also the derivative in all weighted seminorms. -/
theorem tendsto_parameter_quotient
    (hu : ContDiff ℝ ∞ (fun p : ℝ × V => u p.1 p.2))
    (hd : ∀ t x, HasDerivAt (fun s => u s x) (v t x) t)
    (hc : ContinuousAt v 0) :
    Tendsto (fun t : ℝ => t⁻¹ • (u t - u 0)) (𝓝[≠] 0) (𝓝 (v 0)) := by
  rw [(schwartz_withSeminorms ℝ V E).tendsto_nhds]
  rintro ⟨k,n⟩ ε hε
  exact quotient_seminorm hu hd hc k n hε

end UniqueCFT.GNS
end

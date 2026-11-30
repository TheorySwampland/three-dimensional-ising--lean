module

public import NonzeroQFT.AngularHeightGrowth
public import NonzeroQFT.TwoPointTubeStrip

/-! Glue the bounded-height estimates with the heat scale chosen separately at each
point. Common real traces identify different centers, heights, and spectral cutoffs. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Complex Filter Set
open scoped Topology

private theorem convex_heightWindow (s a B : ℝ) : Convex ℝ (twoPointAngularRectangle s a B) := by
  have h : twoPointAngularRectangle s a B = reCLM ⁻¹' Metric.ball s a ∩ imCLM ⁻¹' Metric.ball 0 B := by
    ext z
    simp [twoPointAngularRectangle, Real.dist_eq]
  rw [h]
  exact ((convex_ball s a).linear_preimage reCLM.toLinearMap).inter
    ((convex_ball 0 B).linear_preimage imCLM.toLinearMap)

private theorem angularHeightWindow_eq_on_overlap {s t a d B H : ℝ} {z : ℂ}
    {F G : ℂ → ℂ} (hf : DifferentiableOn ℂ F (twoPointAngularRectangle s a B))
    (hg : DifferentiableOn ℂ G (twoPointAngularRectangle t d H))
    (htrace : ∀ x : ℝ, |x-s| < a → |x-t| < d → F x = G x)
    (hz : z ∈ twoPointAngularRectangle s a B ∩ twoPointAngularRectangle t d H) : F z = G z := by
  let U := twoPointAngularRectangle s a B ∩ twoPointAngularRectangle t d H
  have ho : IsOpen U := (isOpen_twoPointAngularRectangle s a B).inter (isOpen_twoPointAngularRectangle t d H)
  have hc : Convex ℝ U := (convex_heightWindow s a B).inter (convex_heightWindow t d H)
  have hB := (abs_nonneg z.im).trans_lt hz.1.2
  have hH := (abs_nonneg z.im).trans_lt hz.2.2
  have hx : (z.re : ℂ) ∈ U := ⟨⟨hz.1.1, by simpa using hB⟩, ⟨hz.2.1, by simpa using hH⟩⟩
  have ht : Tendsto Complex.ofReal (𝓝[≠] z.re) (𝓝[≠] (z.re : ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun _ hx h => hx (Complex.ofReal_injective h))
  have hnear := ((Complex.continuous_ofReal.tendsto z.re).mono_left
    (nhdsWithin_le_nhds (s := {(z.re : ℝ)}ᶜ))).eventually (ho.mem_nhds hx)
  have he : ∀ᶠ x : ℝ in 𝓝[≠] z.re, F (x : ℂ) = G (x : ℂ) :=
    hnear.mono fun x h => htrace x h.1.1 h.2.1
  exact ((hf.mono inter_subset_left).analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq
    ((hg.mono inter_subset_right).analyticOnNhd ho) hc.isPreconnected hx (ht.frequently he.frequently) hz

/-- At each point of the strip it suffices to construct a holomorphic window with
the right real trace and a bound at that one point. The windows and their widths
may depend on both the real part and the height. -/
theorem angularStrip_of_heightWindows {S : ℝ → ℂ} {t r C : ℝ}
    (h : ∀ (s b : ℝ), |s-t| < r → ∃ (a : ℝ) (F : ℂ → ℂ), 0 < a ∧
      DifferentiableOn ℂ F (twoPointAngularRectangle s a (|b|+1)) ∧
      (∀ x : ℝ, |x-s| < a → F x = S x) ∧
      ‖F ((s : ℂ)+(b:ℂ)*I)‖ ≤ C*(1+|b|)*Real.exp (3*|b|)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (angularVerticalStrip t r) ∧
      (∀ x : ℝ, |x-t| < r → G x = S x) ∧
      ∀ z ∈ angularVerticalStrip t r, ‖G z‖ ≤ C*(1+|z.im|)*Real.exp (3*|z.im|) := by
  classical
  let U := angularVerticalStrip t r
  have hU : IsOpen U := isOpen_lt ((continuous_re.sub continuous_const).abs) continuous_const
  choose a F ha hf ht hb using fun z : U => h z.val.re z.val.im z.2
  let W (z : U) := twoPointAngularRectangle z.val.re (a z) (|z.val.im|+1)
  have hw (z : U) : z.val ∈ W z := ⟨by simpa using ha z, lt_add_one _⟩
  let G (z : ℂ) := if hz : z ∈ U then F ⟨z,hz⟩ z else 0
  have hg {z : ℂ} (hz : z ∈ U) : G z = F ⟨z,hz⟩ z := dite_eq_left hz
  refine ⟨G, fun z hz => ?_, fun x hx => ?_, fun z hz => ?_⟩
  · let i : U := ⟨z,hz⟩
    have hW : W i ∈ 𝓝 z := (isOpen_twoPointAngularRectangle _ _ _).mem_nhds (hw i)
    have he : G =ᶠ[𝓝 z] F i := by
      filter_upwards [hU.mem_nhds hz, hW] with w hwu hwi
      rw [hg hwu]
      let j : U := ⟨w,hwu⟩
      exact angularHeightWindow_eq_on_overlap (hf j) (hf i)
        (fun x hx hy => (ht j x hx).trans (ht i x hy).symm) ⟨hw j,hwi⟩
    exact ((hf i).differentiableAt hW).congr_of_eventuallyEq he |>.differentiableWithinAt
  · let i : U := ⟨(x : ℂ), hx⟩
    exact (hg i.2).trans (ht i x (by simpa [i] using ha i))
  · exact (congrArg norm (hg hz)).le.trans (by simpa using hb ⟨z,hz⟩)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end

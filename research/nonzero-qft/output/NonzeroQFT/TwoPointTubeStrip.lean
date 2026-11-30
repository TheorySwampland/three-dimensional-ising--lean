module

public import NonzeroQFT.AngularStripTrace
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

/-! Bounded-height approximations of a two-point angular strip. -/

@[expose] public section

noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter Set
open scoped Topology

/-- A bounded-height piece of the angular strip. -/
def twoPointAngularRectangle (t r b : ℝ) : Set ℂ :=
  {z | |z.re - t| < r ∧ |z.im| < b}

theorem isOpen_twoPointAngularRectangle (t r b : ℝ) :
    IsOpen (twoPointAngularRectangle t r b) := by
  exact (isOpen_lt ((Complex.continuous_re.sub continuous_const).abs) continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)

private theorem convex_twoPointAngularRectangle (t r b : ℝ) :
    Convex ℝ (twoPointAngularRectangle t r b) := by
  have heq : twoPointAngularRectangle t r b =
      Complex.reCLM ⁻¹' Metric.ball t r ∩ Complex.imCLM ⁻¹' Metric.ball 0 b := by
    ext z
    simp [twoPointAngularRectangle, Real.dist_eq]
  rw [heq]
  exact ((convex_ball t r).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_ball 0 b).linear_preimage Complex.imCLM.toLinearMap)

private theorem eqOn_twoPointAngularRectangle (profile : ℝ → ℂ)
    {t r b c : ℝ} (hb : 0 < b) (hc : 0 < c) {F G : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (twoPointAngularRectangle t r b))
    (hG : DifferentiableOn ℂ G (twoPointAngularRectangle t r c))
    (hFreal : ∀ s : ℝ, |s-t| < r → F s = profile s)
    (hGreal : ∀ s : ℝ, |s-t| < r → G s = profile s) :
    EqOn F G (twoPointAngularRectangle t r b ∩ twoPointAngularRectangle t r c) := by
  let U := twoPointAngularRectangle t r b ∩ twoPointAngularRectangle t r c
  have hU : IsOpen U :=
    (isOpen_twoPointAngularRectangle t r b).inter (isOpen_twoPointAngularRectangle t r c)
  have hpre : IsPreconnected U :=
    ((convex_twoPointAngularRectangle t r b).inter
      (convex_twoPointAngularRectangle t r c)).isPreconnected
  intro z hz
  have hreal : (z.re : ℂ) ∈ U := by
    change (|((z.re : ℂ)).re - t| < r ∧ |((z.re : ℂ)).im| < b) ∧
      (|((z.re : ℂ)).re - t| < r ∧ |((z.re : ℂ)).im| < c)
    exact ⟨by simpa [hb] using hz.1.1, by simpa [hc] using hz.2.1⟩
  have hnear : ∀ᶠ s : ℝ in 𝓝[≠] z.re, (s : ℂ) ∈ U :=
    ((Complex.continuous_ofReal.tendsto z.re).mono_left nhdsWithin_le_nhds).eventually
      (hU.mem_nhds hreal)
  have htrace : ∀ᶠ s : ℝ in 𝓝[≠] z.re, F s = G s := by
    filter_upwards [hnear] with s hs
    have hs' : |s - t| < r := by simpa using hs.1.1
    exact (hFreal s hs').trans (hGreal s hs').symm
  have hmap : MapsTo Complex.ofReal {z.re}ᶜ {(z.re : ℂ)}ᶜ :=
    fun _ hs he => hs (Complex.ofReal_injective he)
  have hlim : Tendsto Complex.ofReal (𝓝[≠] z.re) (𝓝[≠] (z.re : ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin hmap
  exact ((hF.mono inter_subset_left).analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq
    ((hG.mono inter_subset_right).analyticOnNhd hU) hpre hreal (hlim.frequently htrace.frequently) hz

/-- Bounded-height extensions with a common real trace glue on an unbounded strip.
The height can be chosen one unit above each evaluation point to preserve the same
imaginary growth exponent. -/
theorem twoPointAngularStrip_of_rectangles {profile : ℝ → ℂ} {t r C : ℝ}
    (hC : 0 ≤ C)
    (h : ∀ b : ℝ, 0 < b → ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F (twoPointAngularRectangle t r b) ∧
      (∀ s : ℝ, |s-t| < r → F s = profile s) ∧
      ∀ z ∈ twoPointAngularRectangle t r b, ‖F z‖ ≤ C * Real.exp (3 * b)) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (angularVerticalStrip t r) ∧
      (∀ s : ℝ, |s-t| < r → F s = profile s) ∧
      ∀ z ∈ angularVerticalStrip t r, ‖F z‖ ≤
        (C * Real.exp 3) * (1 + |z.im|) * Real.exp (3 * |z.im|) := by
  classical
  have hex (b : Ioi (0 : ℝ)) := h b b.property
  choose F hF htrace hbound using hex
  let height (z : ℂ) : Ioi (0 : ℝ) := ⟨|z.im| + 1, by
    change 0 < |z.im| + 1
    positivity⟩
  let G (z : ℂ) := F (height z) z
  have hself (z : ℂ) (hz : z ∈ angularVerticalStrip t r) :
      z ∈ twoPointAngularRectangle t r (height z) :=
    ⟨hz, lt_add_one _⟩
  have hagree (b : Ioi (0 : ℝ)) : EqOn G (F b) (twoPointAngularRectangle t r b) := by
    intro z hz
    exact eqOn_twoPointAngularRectangle profile (height z).property b.property
      (hF (height z)) (hF b) (htrace (height z)) (htrace b) ⟨hself z hz.1, hz⟩
  refine ⟨G, ?_, fun s hs => htrace (height s) s hs, ?_⟩
  · intro z hz
    have hN := (isOpen_twoPointAngularRectangle t r (height z)).mem_nhds (hself z hz)
    exact (((hF (height z)).differentiableAt hN).congr_of_eventuallyEq
      (eventuallyEq_of_mem hN (hagree (height z)))).differentiableWithinAt
  · intro z hz
    refine (hbound (height z) z (hself z hz)).trans ?_
    change C * Real.exp (3 * (|z.im| + 1)) ≤ _
    rw [mul_add, mul_one, Real.exp_add]
    calc
      _ = (C * Real.exp 3) * Real.exp (3 * |z.im|) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        exact le_mul_of_one_le_right (mul_nonneg hC (Real.exp_nonneg _))
          (le_add_of_nonneg_right (abs_nonneg _))

end ConstructiveQFT.Model.Ising3D.ScalingLimit

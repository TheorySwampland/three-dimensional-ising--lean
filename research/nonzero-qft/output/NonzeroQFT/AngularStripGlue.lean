module

public import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Gluing holomorphic vertical strips

The overlap argument generalizes Zhongpu Qiu's `IsingRotation.glue_angularStrips`
to a strip of variable radius at each real center.
[Qiu's formalization](https://github.com/whyihaveyou/rp-rotation-lean/blob/d356bb2f5c5a5966d608cc900ccd372c81373389/MathlibProbe/AngularStrip.lean)
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
-/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter Set
open scoped Topology

/-- The vertical strip of horizontal radius `r` around the real coordinate `t`. -/
def angularVerticalStrip (t r : ℝ) : Set ℂ := {z | |z.re - t| < r}

@[simp] theorem mem_angularVerticalStrip {t r : ℝ} {z : ℂ} :
    z ∈ angularVerticalStrip t r ↔ |z.re - t| < r := Iff.rfl

private theorem angularVerticalStrip_eq_preimage (t r : ℝ) :
    angularVerticalStrip t r = Complex.re ⁻¹' Metric.ball t r := by
  ext z
  simp [Real.dist_eq]

private theorem isOpen_angularVerticalStrip (t r : ℝ) : IsOpen (angularVerticalStrip t r) := by
  rw [angularVerticalStrip_eq_preimage]
  exact Metric.isOpen_ball.preimage Complex.continuous_re

private theorem convex_angularVerticalStrip (t r : ℝ) : Convex ℝ (angularVerticalStrip t r) := by
  rw [angularVerticalStrip_eq_preimage]
  exact (convex_ball t r).linear_preimage Complex.reCLM.toLinearMap

private theorem eqOn_verticalStrip_overlap (h : ℝ → ℂ) (r : ℝ → ℝ) (F : ℝ → ℂ → ℂ)
    (hF : ∀ t, DifferentiableOn ℂ (F t) (angularVerticalStrip t (r t)))
    (hreal : ∀ (t s : ℝ), |s - t| < r t → F t (s : ℂ) = h s) (a b : ℝ) :
    EqOn (F a) (F b) (angularVerticalStrip a (r a) ∩ angularVerticalStrip b (r b)) := by
  let S := angularVerticalStrip a (r a) ∩ angularVerticalStrip b (r b)
  have hS : IsOpen S := (isOpen_angularVerticalStrip a _).inter (isOpen_angularVerticalStrip b _)
  have hconvex : Convex ℝ S := (convex_angularVerticalStrip a _).inter (convex_angularVerticalStrip b _)
  have ha : AnalyticOnNhd ℂ (F a) S := ((hF a).mono inter_subset_left).analyticOnNhd hS
  have hb : AnalyticOnNhd ℂ (F b) S := ((hF b).mono inter_subset_right).analyticOnNhd hS
  intro z hz
  have hx : (z.re : ℂ) ∈ S := by
    simpa only [S, mem_inter_iff, mem_angularVerticalStrip, Complex.ofReal_re] using hz
  have hmap : MapsTo Complex.ofReal {z.re}ᶜ {(z.re : ℂ)}ᶜ :=
    fun _ hs he => hs (Complex.ofReal_injective he)
  have htend : Tendsto Complex.ofReal (𝓝[≠] z.re) (𝓝[≠] (z.re : ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin hmap
  have hnear : ∀ᶠ s : ℝ in 𝓝[≠] z.re, (s : ℂ) ∈ S :=
    ((Complex.continuous_ofReal.tendsto z.re).mono_left nhdsWithin_le_nhds).eventually (hS.mem_nhds hx)
  have htrace : ∀ᶠ s : ℝ in 𝓝[≠] z.re, F a (s : ℂ) = F b (s : ℂ) := by
    filter_upwards [hnear] with s hs
    exact (hreal a s (by simpa only [mem_angularVerticalStrip, Complex.ofReal_re] using hs.1)).trans
      (hreal b s (by simpa only [mem_angularVerticalStrip, Complex.ofReal_re] using hs.2)).symm
  exact ha.eqOn_of_preconnected_of_frequently_eq hb hconvex.isPreconnected hx
    (htend.frequently htrace.frequently) hz

/-- Holomorphic charts on vertical strips with the same real trace extend to an entire
function when each real coordinate is the center of a strip of positive radius. -/
theorem exists_entire_of_vertical_strips (h : ℝ → ℂ) (r : ℝ → ℝ) (hr : ∀ t, 0 < r t)
    (F : ℝ → ℂ → ℂ)
    (hF : ∀ t, DifferentiableOn ℂ (F t) (angularVerticalStrip t (r t)))
    (hreal : ∀ (t s : ℝ), |s - t| < r t → F t (s : ℂ) = h s) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      (∀ t, EqOn G (F t) (angularVerticalStrip t (r t))) ∧ (∀ t : ℝ, G t = h t) := by
  let G (z : ℂ) := F z.re z
  have hcenter (z : ℂ) : z ∈ angularVerticalStrip z.re (r z.re) := by
    simpa only [mem_angularVerticalStrip, sub_self, abs_zero] using hr z.re
  have hchart (t : ℝ) : EqOn G (F t) (angularVerticalStrip t (r t)) := fun z hz =>
    eqOn_verticalStrip_overlap h r F hF hreal z.re t ⟨hcenter z, hz⟩
  refine ⟨G, ?_, hchart, fun t => ?_⟩
  · intro z
    have hlocal := (isOpen_angularVerticalStrip z.re _).mem_nhds (hcenter z)
    exact ((hF z.re).differentiableAt hlocal).congr_of_eventuallyEq
      (eventuallyEq_of_mem hlocal (hchart z.re))
  · simpa only [G, Complex.ofReal_re] using hreal t t (by simpa only [sub_self, abs_zero] using hr t)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end

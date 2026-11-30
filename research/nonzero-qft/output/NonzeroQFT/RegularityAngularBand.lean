module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

/-! Gluing disk extensions of a real-periodic trace on a horizontal strip. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Set Metric Filter Function
open scoped Topology

private theorem eqOn_of_real_trace_near {f g : ℂ → ℂ} {U : Set ℂ} {s : ℝ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) (hU : IsPreconnected U)
    (hs : (s : ℂ) ∈ U) (hr : ∀ᶠ t : ℝ in 𝓝 s, f t = g t) : EqOn f g U := by
  have hmap : MapsTo Complex.ofReal {s}ᶜ {(s : ℂ)}ᶜ :=
    fun _ hs he => hs (Complex.ofReal_injective he)
  have htend : Tendsto Complex.ofReal (𝓝[≠] s) (𝓝[≠] (s : ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin hmap
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hU hs
    (htend.frequently (hr.filter_mono nhdsWithin_le_nhds).frequently)

/-- Disk extensions of uniform radius with a common bound glue into one bounded
holomorphic function on the horizontal strip. It inherits the real trace's period. -/
theorem exists_periodic_horizontal_strip_of_disks {h : ℝ → ℂ} {T r B : ℝ}
    (hp : Periodic h T) (hr : 0 < r)
    (hdisks : ∀ t : ℝ, ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball (t : ℂ) r) ∧
      (∀ z ∈ ball (t : ℂ) r, ‖F z‖ ≤ B) ∧ ∀ s : ℝ, (s : ℂ) ∈ ball (t : ℂ) r → F s = h s) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {z | |z.im| < r} ∧
      (∀ z : ℂ, |z.im| < r → ‖G z‖ ≤ B) ∧ (∀ t : ℝ, G t = h t) ∧ Periodic G (T : ℂ) := by
  classical
  choose F hF hbound htrace using hdisks
  let U := {z : ℂ | |z.im| < r}
  let G (z : ℂ) := if z ∈ U then F z.re z else 0
  have hu : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hdist (z : ℂ) : dist z (z.re : ℂ) = |z.im| := by
    have he : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
    simp [dist_eq_norm, he]
  have hproj (z : ℂ) (t : ℝ) : dist (z.re : ℂ) (t : ℂ) ≤ dist z (t : ℂ) := by
    simpa only [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm (z - (t : ℂ))
  have hcenter (z : ℂ) (hz : z ∈ U) : z ∈ ball (z.re : ℂ) r := by
    simpa only [mem_ball, hdist] using (show |z.im| < r from hz)
  have hchart (t : ℝ) : EqOn G (F t) (ball (t : ℂ) r) := by
    intro z hz
    have hzu : z ∈ U := by
      simpa only [U, mem_ofPred_eq, Complex.sub_im, Complex.ofReal_im, sub_zero] using
        (Complex.abs_im_le_norm (z - (t : ℂ))).trans_lt (mem_ball_zero_iff.mp
          (show z - (t : ℂ) ∈ ball 0 r by simpa only [mem_ball, dist_eq_norm, sub_zero] using hz))
    let V := ball (z.re : ℂ) r ∩ ball (t : ℂ) r
    have hv : IsOpen V := isOpen_ball.inter isOpen_ball
    have hre : (z.re : ℂ) ∈ V := ⟨mem_ball_self hr, (hproj z t).trans_lt hz⟩
    have hal := ((hF z.re).mono (s := V) inter_subset_left).analyticOnNhd hv
    have hbl := ((hF t).mono (s := V) inter_subset_right).analyticOnNhd hv
    have hvreal := (Complex.continuous_ofReal.tendsto z.re).eventually (hv.mem_nhds hre)
    have he := eqOn_of_real_trace_near hal hbl ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected hre
      (hvreal.mono fun s hs => (htrace z.re s hs.1).trans (htrace t s hs.2).symm)
    simpa only [G, ite_eq_left hzu] using he ⟨hcenter z hzu, hz⟩
  have hG : DifferentiableOn ℂ G U := by
    intro z hz
    have hmem := isOpen_ball.mem_nhds (hcenter z hz)
    exact (((hF z.re).differentiableAt hmem).congr_of_eventuallyEq
      (eventuallyEq_of_mem hmem (hchart z.re))).differentiableWithinAt
  have hGreal (t : ℝ) : G (t : ℂ) = h t :=
    (hchart t (mem_ball_self hr)).trans (htrace t t (mem_ball_self hr))
  refine ⟨G, hG, fun z hz => (hchart z.re (hcenter z hz)) ▸ hbound z.re z (hcenter z hz), hGreal, ?_⟩
  have hmem (z : ℂ) : z + (T : ℂ) ∈ U ↔ z ∈ U := by simp [U]
  let L (z : ℂ) := z + (T : ℂ)
  have hL : AnalyticOnNhd ℂ (G ∘ L) U :=
    (hG.comp (differentiable_id.add_const _).differentiableOn (fun z hz => (hmem z).mpr hz)).analyticOnNhd hu
  have hU : Convex ℝ U := by
    have he : U = Complex.imCLM.toLinearMap ⁻¹' ball (0 : ℝ) r := by
      ext z
      simp [U]
    rw [he]
    exact (convex_ball (0 : ℝ) r).linear_preimage Complex.imCLM.toLinearMap
  have hper : EqOn (G ∘ L) G U :=
    eqOn_of_real_trace_near (s := 0) hL (hG.analyticOnNhd hu) hU.isPreconnected (by simpa [U] using hr)
      (Eventually.of_forall fun t => by simp only [Function.comp_apply, L, ← Complex.ofReal_add, hGreal, hp t])
  intro z
  by_cases hz : z ∈ U
  · exact hper hz
  · simp [G, hz, (hmem z).not.mpr hz]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end

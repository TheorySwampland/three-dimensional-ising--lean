module

public import UniqueCFT.Conformal.Domain.Trace
import Mathlib.Tactic.Linarith

/-!
# Uniqueness from a real ray

A continuous boundary value on only one ray already determines a
holomorphic vector on the upper half-plane. This permits changes of
coordinate without prescribing any value at the branch point.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Inclusion


open Complex Set Filter
open scoped Topology

private theorem scalar_ray {F : ℂ → ℂ} {b : ℝ}
    (hd : DifferentiableOn ℂ F EOW.UpperHalfPlane)
    (hc : ∀ t : ℝ, t < b → ContinuousWithinAt F {z : ℂ | 0 ≤ z.im} t)
    (he : ∀ t : ℝ, t < b → F t = 0) {z : ℂ} (hz : 0 < z.im) : F z = 0 := by
  have hu := SCV.uniqueness_of_boundary_zero_on_interval (b-2) b (by linarith) hd
    (fun x _ hx => he x hx)
    (fun x _ hx => (hc x hx).mono (fun w hy => (show 0 < w.im from hy).le))
    (fun x _ hx => (hc x hx).mono (fun w hy => (show w.im = 0 from hy).ge))
  let m := (b-2+b)/2
  let w : ℂ := m + (1/2 : ℝ) * I
  have hm : w ∈ Metric.ball (m : ℂ) ((b-(b-2))/2) := by
    rw [Metric.mem_ball, Complex.dist_eq]
    simp only [w, add_sub_cancel_left, norm_mul, norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (1/2:ℝ))]
    linarith
  have hw : w ∈ EOW.UpperHalfPlane := by
    change 0 < w.im
    norm_num [w]
  have h₀ : F =ᶠ[𝓝 w] (fun _ => 0) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hm, EOW.upperHalfPlane_isOpen.mem_nhds hw]
      with u hm' hw' using hu u hm' hw'
  have hp : IsPreconnected EOW.UpperHalfPlane :=
    (convex_halfSpace_gt Complex.imLm.isLinear 0).isPreconnected
  exact (hd.analyticOnNhd EOW.upperHalfPlane_isOpen).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hp hw h₀ (show z ∈ EOW.UpperHalfPlane from hz)

theorem unique_on_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F G : ℂ → E} {b : ℝ}
    (hf : DifferentiableOn ℂ F EOW.UpperHalfPlane)
    (hg : DifferentiableOn ℂ G EOW.UpperHalfPlane)
    (hfc : ∀ t : ℝ, t < b → ContinuousWithinAt F {z : ℂ | 0 ≤ z.im} t)
    (hgc : ∀ t : ℝ, t < b → ContinuousWithinAt G {z : ℂ | 0 ≤ z.im} t)
    (he : ∀ t : ℝ, t < b → F t = G t) {z : ℂ} (hz : 0 < z.im) : F z = G z := by
  apply sub_eq_zero.mp
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ)
  intro φ
  refine scalar_ray (F := fun u => φ (F u - G u)) (b := b)
    (φ.differentiable.comp_differentiableOn (hf.sub hg)) ?_ ?_ hz
  · exact fun t ht => φ.continuous.continuousAt.comp_continuousWithinAt
      ((hfc t ht).sub (hgc t ht))
  · intro t ht
    rw [he t ht, sub_self, map_zero]

end UniqueCFT.Modular.Inclusion
end

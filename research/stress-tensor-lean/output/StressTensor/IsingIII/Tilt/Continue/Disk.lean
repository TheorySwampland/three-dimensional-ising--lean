module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Convex
import StressTensor.IsingIII.RealTime.Candidate.Continuation

/-! A single complex disk works for all nearby starting points.
The initial identities on the real axis only have to hold as germs
at each point, even when their real neighborhoods shrink. -/

@[expose] public section
namespace StressTensor.IsingIII.Tilt

open Filter Metric Set
open scoped Topology

#check @mem_nhds_prod_iff
#check @Metric.mem_nhds_iff
#check @mem_ball_zero_iff
#check @convex_ball
#check @Convex.isPreconnected
#check @RealTime.Candidate.line_punctured
#check @AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq

theorem continue_disk_joint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set E}
    (hΩ : IsOpen Ω) {B : ℂ → E → E} (hb : Continuous (Function.uncurry B))
    {F : E → ℂ} {G : ℂ → E → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : ∀ z x, ‖z‖ < r → B z x ∈ Ω → AnalyticAt ℂ (fun w => G w x) z)
    (he : ∀ x ∈ Ω, ∀ᶠ t : ℝ in 𝓝 0, F x = G (t : ℂ) x)
    {x : E} (hx : x ∈ Ω) (hx' : B 0 x ∈ Ω) :
    ∀ᶠ p : ℂ × E in 𝓝 (0, x), F p.2 = G p.1 p.2 := by
  have hu : ∀ᶠ p : ℂ × E in 𝓝 (0, x), B p.1 p.2 ∈ Ω :=
    (hb.tendsto (0, x)) (hΩ.mem_nhds hx')
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hu
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (ball_mem_nhds (0 : ℂ) hr))
  refine mem_nhds_prod_iff.mpr ⟨ball (0 : ℂ) δ, ball_mem_nhds _ hδ, V ∩ Ω,
    inter_mem hV (hΩ.mem_nhds hx), ?_⟩
  rintro ⟨z, y⟩ ⟨hz, hy, hΩy⟩
  have ha : AnalyticOnNhd ℂ (fun w => G w y) (ball (0 : ℂ) δ) := by
    intro w hw
    exact hg w y (mem_ball_zero_iff.mp (hd hw).2) (hUV (a := (w, y)) ⟨(hd hw).1, hy⟩)
  have hf : ∃ᶠ w in 𝓝[≠] (0 : ℂ), F y = G w y := by
    have ht : Tendsto Complex.ofReal (𝓝[≠] 0) (𝓝[≠] 0) := by
      simpa only [mul_one] using RealTime.Candidate.line_punctured 1 one_ne_zero
    apply ht.frequently
    have he' : ∀ᶠ t : ℝ in 𝓝[≠] 0, F y = G (t : ℂ) y :=
      (he y hΩy).filter_mono nhdsWithin_le_nhds
    exact he'.frequently
  exact (analyticOnNhd_const (v := F y)).eqOn_of_preconnected_of_frequently_eq ha
    (convex_ball (0 : ℂ) δ).isPreconnected (mem_ball_self hδ) hf hz

theorem continue_disk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set E}
    (hΩ : IsOpen Ω) {B : ℂ → E → E} (hb : Continuous (Function.uncurry B))
    {F : E → ℂ} {G : ℂ → E → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : ∀ z x, ‖z‖ < r → B z x ∈ Ω → AnalyticAt ℂ (fun w => G w x) z)
    (he : ∀ x ∈ Ω, ∀ᶠ t : ℝ in 𝓝 0, F x = G (t : ℂ) x)
    {x : E} (hx : x ∈ Ω) (hx' : B 0 x ∈ Ω) :
    ∀ᶠ z : ℂ in 𝓝 0, ∀ᶠ y in 𝓝 x, F y = G z y := by
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp
    (continue_disk_joint hΩ hb hr hg he hx hx')
  filter_upwards [hU] with z hz
  filter_upwards [hV] with y hy
  exact hUV (a := (z, y)) ⟨hz, hy⟩

set_option pp.proofs true in
#check @continue_disk_joint
#print axioms continue_disk_joint
set_option pp.proofs true in
#check @continue_disk
#print axioms continue_disk

end StressTensor.IsingIII.Tilt

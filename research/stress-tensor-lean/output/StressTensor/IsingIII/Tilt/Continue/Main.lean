module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Basic
import StressTensor.IsingIII.RealTime.Candidate.Continuation

/-! Continuation from the real germ to a compact imaginary segment.
Joint continuity keeps the entire segment in the open domain for all
nearby starting points. The real germ may vary with the starting point. -/

@[expose] public section
namespace StressTensor.IsingIII.Tilt

open Filter Set
open scoped Topology

#check @IsCompact.eventually_forall_of_forall_eventually
#check @RealTime.Candidate.line_punctured
#check @AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq

theorem continue_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set E}
    (hΩ : IsOpen Ω) {B : ℂ → E → E} (hb : Continuous (Function.uncurry B))
    {F : E → ℂ} {G : ℂ → E → ℂ} {r θ : ℝ} (hθ : 0 < θ) (hr : θ < r)
    (hg : ∀ z x, ‖z‖ < r → B z x ∈ Ω → AnalyticAt ℂ (fun w => G w x) z)
    (he : ∀ x ∈ Ω, ∀ᶠ t : ℝ in 𝓝 0, F x = G (t : ℂ) x)
    {x : E} (hx : x ∈ Ω) (hp : ∀ t ∈ Icc (0 : ℝ) θ, B ((t : ℂ) * Complex.I) x ∈ Ω) :
    ∀ᶠ y in 𝓝 x, F y = G ((θ : ℂ) * Complex.I) y := by
  let p (t : ℝ) := (t : ℂ) * Complex.I
  have hc : Continuous p := Complex.continuous_ofReal.mul continuous_const
  have hu : ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0 : ℝ) θ, B (p t) y ∈ Ω := by
    have h : Continuous (fun u : E × ℝ => B (p u.2) u.1) :=
      hb.comp ((hc.comp continuous_snd).prodMk continuous_fst)
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    exact (h.tendsto (x, t)) (hΩ.mem_nhds (hp t ht))
  let S := p '' Icc (0 : ℝ) θ
  have hs : IsPreconnected S := isPreconnected_Icc.image p hc.continuousOn
  have h₀ : (0 : ℂ) ∈ S := ⟨0, ⟨le_rfl, hθ.le⟩, by simp [p]⟩
  have h₁ : (θ : ℂ) * Complex.I ∈ S := ⟨θ, ⟨hθ.le, le_rfl⟩, rfl⟩
  filter_upwards [hΩ.mem_nhds hx, hu] with y hy hpath
  have ha : AnalyticOnNhd ℂ (fun w => G w y) S := by
    rintro _ ⟨t, ht, rfl⟩
    refine hg (p t) y ?_ (hpath t ht)
    rw [show p t = (t : ℂ) * Complex.I from rfl, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact ht.2.trans_lt hr
  have hf : ∃ᶠ z in 𝓝[≠] (0 : ℂ), F y = G z y := by
    have ht : Tendsto Complex.ofReal (𝓝[≠] 0) (𝓝[≠] 0) := by
      simpa only [mul_one] using RealTime.Candidate.line_punctured 1 one_ne_zero
    apply ht.frequently
    have he' : ∀ᶠ t : ℝ in 𝓝[≠] 0, F y = G (t : ℂ) y :=
      (he y hy).filter_mono nhdsWithin_le_nhds
    exact he'.frequently
  exact (analyticOnNhd_const (v := F y)).eqOn_of_preconnected_of_frequently_eq ha hs h₀ hf h₁

set_option pp.proofs true in
#check @continue_segment
#print axioms continue_segment

end StressTensor.IsingIII.Tilt

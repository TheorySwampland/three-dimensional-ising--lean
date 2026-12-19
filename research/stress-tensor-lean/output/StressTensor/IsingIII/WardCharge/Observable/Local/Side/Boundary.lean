module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Side.Basic
import OSReconstruction.SCV.SchwartzComplete
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Localize the horizontal slices by a fixed smooth cutoff. Weak
convergence of these distributions also holds on a convergent family
of tests, even when the edge is approached from both sides. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Side

open Filter MeasureTheory Complex
open scoped Topology ContDiff SchwartzMap

variable {G : ℂ → ℂ} {R : ℝ}

private theorem slice_growth (hg : DifferentiableOn ℂ G (offAxis R))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : ∀ t ∈ tsupport χ, |t| ≤ 7 * R / 8)
    {ε : ℝ} (hε : |ε| < R / 8) (hn : ε ≠ 0) :
    Function.HasTemperateGrowth (fun t : ℝ => G ((t : ℂ) + ε * I) * (χ t : ℂ)) := by
  have hk : HasCompactSupport (fun t => (χ t : ℂ)) := hc.comp_left Complex.ofReal_zero
  refine HasCompactSupport.hasTemperateGrowth (hk.mul_left (f := fun t : ℝ =>
    G ((t : ℂ) + ε * I))) (contDiff_iff_contDiffAt.mpr fun t => ?_)
  by_cases ht : t ∈ tsupport χ
  · have hz : (t : ℂ) + ε * I ∈ offAxis R := by
      refine ⟨(norm_add_le _ _).trans_lt ?_, by simpa using hn⟩
      rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      linarith only [hs t ht, hε]
    have hd : ContDiffAt ℂ ∞ G ((t : ℂ) + ε * I) :=
      (hg.contDiffOn (isOpen_offAxis R)).contDiffAt ((isOpen_offAxis R).mem_nhds hz)
    have ha : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ) + ε * I) :=
      ofRealCLM.contDiff.add contDiff_const
    exact ((hd.restrict_scalars ℝ).comp t ha.contDiffAt).mul
      (ofRealCLM.contDiff.comp hχ).contDiffAt
  apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ht] with u hu
  change χ u = 0 at hu
  rw [hu, ofReal_zero, mul_zero]

private def slice (G : ℂ → ℂ) (χ : ℝ → ℝ) (ε : ℝ) : 𝓢(ℝ, ℂ) →L[ℝ] ℂ :=
  ((SchwartzMap.integralCLM ℂ volume).comp
    (SchwartzMap.smulLeftCLM ℂ (fun t : ℝ => G ((t : ℂ) + ε * I) * (χ t : ℂ)))).restrictScalars ℝ

private theorem slice_apply (hg : DifferentiableOn ℂ G (offAxis R))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : ∀ t ∈ tsupport χ, |t| ≤ 7 * R / 8)
    {ε : ℝ} (hε : |ε| < R / 8) (hn : ε ≠ 0) (ψ : 𝓢(ℝ, ℂ)) :
    slice G χ ε ψ = ∫ t : ℝ, G ((t : ℂ) + ε * I) * ((χ t : ℂ) * ψ t) := by
  have ht := slice_growth hg hχ hc hs hε hn
  unfold slice
  change (∫ t : ℝ, SchwartzMap.smulLeftCLM ℂ
    (fun x : ℝ => G ((x : ℂ) + ε * I) * (χ x : ℂ)) ψ t) = _
  simp only [SchwartzMap.smulLeftCLM_apply_apply ht, smul_eq_mul, mul_assoc]

/-- One continuous linear functional describes the joint limit when the
test stays in the inner interval. Its values on other tests are unused. -/
theorem Regular.moving (h : Regular G R) (hg : DifferentiableOn ℂ G (offAxis R)) :
    ∃ S : 𝓢(ℝ, ℂ) →L[ℝ] ℂ, ∀ {α : Type} {l : Filter α} [l.IsCountablyGenerated]
      {ε : α → ℝ} {ψ : α → 𝓢(ℝ, ℂ)} {f : 𝓢(ℝ, ℂ)},
      Tendsto ε l (𝓝[≠] 0) → Tendsto ψ l (𝓝 f) →
      (∀ᶠ a in l, ∀ t, ψ a t ≠ 0 → |t| ≤ 3 * R / 4) →
      Tendsto (fun a => ∫ t : ℝ, G ((t : ℂ) + ε a * I) * ψ a t) l (𝓝 (S f)) := by
  have hr := h.pos
  let b : ContDiffBump (0 : ℝ) := ⟨3 * R / 4, 7 * R / 8, by positivity, by linarith⟩
  have hs (t : ℝ) (ht : t ∈ tsupport (b : ℝ → ℝ)) : |t| ≤ 7 * R / 8 := by
    rw [b.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero] at ht
    exact ht
  let χ := fun t => (b t : ℂ)
  have hc : HasCompactSupport χ := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hd : Function.HasTemperateGrowth χ :=
    hc.hasTemperateGrowth (ofRealCLM.contDiff.comp b.contDiff)
  let M := SchwartzMap.smulLeftCLM ℂ χ
  obtain ⟨L, hL⟩ := h.boundary
  let S := L.comp (M.restrictScalars ℝ)
  have hb : ∀ᶠ u in 𝓝[≠] (0 : ℝ), |u| < R / 8 := by
    exact ((continuous_abs.tendsto (0 : ℝ)).eventually_lt_const
      (show |(0 : ℝ)| < R / 8 by rw [abs_zero]; positivity)).filter_mono nhdsWithin_le_nhds
  have hT (φ : 𝓢(ℝ, ℂ)) : Tendsto (fun u => slice G b u φ) (𝓝[≠] 0) (𝓝 (S φ)) := by
    have hw : tsupport ⇑(M φ) ⊆ tsupport (b : ℝ → ℝ) := by
      intro t ht
      have hh := (SchwartzMap.tsupport_smulLeftCLM_subset χ φ ht).2
      have hi : Function.support χ ⊆ Function.support (b : ℝ → ℝ) := by
        intro u hu
        exact fun hu₀ => hu (by simp only [χ, hu₀, ofReal_zero])
      exact closure_mono hi hh
    have hk : HasCompactSupport ⇑(M φ) :=
      b.hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport _) hw
    refine (hL (M φ) hk (fun t ht => (hs t (hw ht)).trans_lt (by linarith))).congr' ?_
    filter_upwards [hb, self_mem_nhdsWithin] with u hu (hn : u ≠ 0)
    rw [slice_apply hg b.contDiff b.hasCompactSupport hs hu hn]
    simp only [M, SchwartzMap.smulLeftCLM_apply_apply hd, smul_eq_mul, χ]
  refine ⟨S, ?_⟩
  intro α l _ ε ψ f he hp hh
  refine (SchwartzMap.tempered_apply_tendsto_of_tendsto_filter
    (T := fun a => slice G b (ε a)) (S := S) (fun φ => (hT φ).comp he) hp).congr' ?_
  filter_upwards [he.eventually hb, he.eventually self_mem_nhdsWithin, hh]
    with a ha (hn : ε a ≠ 0) hψ
  rw [slice_apply hg b.contDiff b.hasCompactSupport hs ha hn]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : ψ a t = 0
  · simp only [ht, mul_zero]
  have ht' : b t = 1 := b.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact hψ t ht)
  simp only [ht', ofReal_one, one_mul]

end StressTensor.IsingIII.WardCharge.Observable.Local.Side
end

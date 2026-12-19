module

public import StressTensor.IsingIII.RealTime.Glue.Integral
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! A common continuation across the imaginary axis for a complex
parameter. The weighted Cauchy formula determines the extension for
each real parameter. Uniqueness on the parameter half-plane propagates
the formula while retaining joint continuity on the whole cylinder. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Glue

open Set Metric Filter MeasureTheory Complex
open scoped Topology ComplexConjugate

variable {r C : ℝ} {F : ℂ → ℂ → ℂ} {z k : ℂ}

/-- The inverse polynomial is only used inside the disk. -/
def continuation (r : ℝ) (F : ℂ → ℂ → ℂ) (q : ℂ × ℂ) : ℂ :=
  ((2 * Real.pi * I : ℂ)⁻¹ * raw r F q.1 q.2) / weight r q.1

theorem agrees {f : ℂ → ℂ} (hr : 0 < r) (hc : ContinuousOn f (closedBall 0 r))
    (hd : DifferentiableOn ℂ f (ball 0 r))
    (he : ∀ w : ℂ, ‖w‖ = r → w.re ≠ 0 → f w = F w k)
    (hz : ‖z‖ < r) : continuation r F (z,k) = f z := by
  have hw := weight_holomorphic r
  have hf : DiffContOnCl ℂ (fun w => weight r w * f w) (ball 0 r) :=
    DiffContOnCl.mk_ball (hw.differentiableOn.mul hd) (hw.continuous.continuousOn.mul hc)
  have hh : raw r F z k =
      ∮ w in C(0, r), (w-z)⁻¹ • (weight r w * f w) := by
    refine circleIntegral.integral_congr hr.le ?_
    intro w h
    have hn : ‖w‖ = r := by simpa only [mem_sphere, dist_zero_right] using h
    by_cases h0 : w.re = 0
    · simp only [weighted, weight_zero hn h0, zero_mul]
    · simp only [weighted, he w hn h0]
  have hz' : z ∈ ball (0 : ℂ) r := by simpa only [mem_ball, dist_zero_right] using hz
  change ((2 * Real.pi * I : ℂ)⁻¹ • raw r F z k) / weight r z = f z
  rw [hh, hf.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz']
  exact mul_div_cancel_left₀ _ (weight_ne hz)

theorem parameter_unique {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {k | r < k.re})
    (hg : DifferentiableOn ℂ g {k | r < k.re})
    (he : ∀ t : ℝ, r < t → f t = g t) : EqOn f g {k | r < k.re} := by
  have ho := open_parameter r
  have hp : IsPreconnected {k : ℂ | r < k.re} := (convex_halfSpace_gt reLm.isLinear r).isPreconnected
  have hr : r < r+1 := lt_add_one _
  apply (hf.analyticOnNhd ho).eqOn_of_preconnected_of_mem_closure (hg.analyticOnNhd ho) hp
    (show ((r+1 : ℝ) : ℂ) ∈ {k : ℂ | r < k.re} from hr)
  apply mem_closure_of_tendsto ((continuous_ofReal.tendsto (r+1)).mono_left
    (nhdsWithin_le_nhds (s := Ioi (r+1))))
  filter_upwards [self_mem_nhdsWithin] with t (ht : r+1 < t)
  exact ⟨he t (hr.trans ht), fun h => ht.ne' (ofReal_injective h)⟩

namespace Boundary

variable (b : Boundary F r C)
include b

theorem first (hk : r < k.re) :
    DifferentiableOn ℂ (fun z => continuation r F (z,k)) (ball 0 r) := by
  exact ((b.raw_first hk).const_mul (2 * Real.pi * I : ℂ)⁻¹).div
    (weight_holomorphic r).differentiableOn (fun _ hz =>
      weight_ne (by simpa only [mem_ball, dist_zero_right] using hz))

theorem second (hz : ‖z‖ < r) :
    DifferentiableOn ℂ (fun k => continuation r F (z,k)) {k | r < k.re} :=
  ((b.raw_second hz).const_mul (2 * Real.pi * I : ℂ)⁻¹).div_const (weight r z)

theorem joint_at {q : ℂ × ℂ} (hz : ‖q.1‖ < r) (hk : r < q.2.re) :
    ContinuousAt (continuation r F) q := by
  have h₁ : ContinuousAt (fun _ : ℂ × ℂ => (2 * Real.pi * I : ℂ)⁻¹) q := continuousAt_const
  exact (h₁.mul (b.raw_joint_at hz hk)).div
    ((weight_holomorphic r).continuous.continuousAt.comp continuousAt_fst) (weight_ne hz)

theorem joint : ContinuousOn (continuation r F) {q | ‖q.1‖ < r ∧ r < q.2.re} :=
  fun _ hq => (b.joint_at hq.1 hq.2).continuousWithinAt

/-- It suffices to test extendibility at real parameter values. -/
theorem eq_off_axis (hz : ‖z‖ < r) (hz₀ : z.re ≠ 0) (hk : r < k.re)
    (hd : DifferentiableOn ℂ (F z) {k | r < k.re})
    (he : ∀ t : ℝ, r < t → ∃ f : ℂ → ℂ, ContinuousOn f (closedBall 0 r) ∧
      DifferentiableOn ℂ f (ball 0 r) ∧ ∀ w : ℂ, ‖w‖ ≤ r → w.re ≠ 0 → f w = F w t) :
    continuation r F (z,k) = F z k := by
  refine parameter_unique (b.second hz) hd ?_ (show k ∈ {w : ℂ | r < w.re} from hk)
  intro t ht
  obtain ⟨f,hc,hf,hw⟩ := he t ht
  exact (agrees b.pos hc hf (fun w hn => hw w hn.le) hz).trans (hw z hz.le hz₀)

end Boundary

/-- The two branches have a single jointly continuous extension,
holomorphic in the first variable on every complex parameter slice. -/
theorem extend (hr : 0 < r)
    (hc : ∀ k : ℂ, r < k.re → ContinuousOn (fun z => F z k) {z | ‖z‖ ≤ r ∧ z.re ≠ 0})
    (hk : ∀ z : ℂ, ‖z‖ ≤ r → z.re ≠ 0 → DifferentiableOn ℂ (F z) {k | r < k.re})
    (hb : ∀ z k : ℂ, ‖z‖ ≤ r → z.re ≠ 0 → r < k.re → ‖F z k‖ ≤ C * (|z.re|^3)⁻¹)
    (he : ∀ k : ℝ, r < k → ∃ f : ℂ → ℂ, ContinuousOn f (closedBall 0 r) ∧
      DifferentiableOn ℂ f (ball 0 r) ∧ ∀ z : ℂ, ‖z‖ ≤ r → z.re ≠ 0 → f z = F z k) :
    ∃ G : ℂ × ℂ → ℂ, ContinuousOn G {q | ‖q.1‖ < r ∧ r < q.2.re} ∧
      (∀ z k : ℂ, ‖z‖ < r → z.re ≠ 0 → r < k.re → G (z,k) = F z k) ∧
      ∀ k : ℂ, r < k.re → DifferentiableOn ℂ (fun z => G (z,k)) (ball 0 r) := by
  have b : Boundary F r C := ⟨hr,
    fun k h => (hc k h).mono (fun _ hw => ⟨hw.1.le,hw.2⟩),
    fun z hz => hk z hz.le, fun z k hz => hb z k hz.le⟩
  exact ⟨continuation r F, b.joint,
    fun z _ hz h₀ h => b.eq_off_axis hz h₀ h (hk z hz.le h₀) he, fun _ h => b.first h⟩

end StressTensor.IsingIII.RealTime.Glue
end

module

public import UniqueCFT.Model.Report.ProbeSupport
public import UniqueCFT.Lattice.Report.Acceptance
public import UniqueCFT.Lattice.Report.Response.Block.Gain
import UniqueCFT.Lattice.Even.Cosine
import Mathlib.Tactic.Linarith

/-! The even bit can be predicted at both amplitudes from the
physical fine-letter table, uniformly in the input instrument. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Probe

open MeasureTheory Filter Mixing QFTModel.Ising3D
open Response.Block (target entries U absError target_local error_local)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {s n : ℕ}
    {r α β ε : ℝ} {f : RealTest}

def response (W : Allowed P s) (n : ℕ) (f : RealTest) (α : ℝ) :=
  ((entries W.copies n).law ν.val).mean
    (fun y => Restart.gauge ((α*W.referenceGain n)*U n f P.menu.mark y))

theorem response_lower (W : Allowed P s) (n : ℕ) (f : RealTest)
    (ha : α ∈ Set.Icc (1/2:ℝ) 2) (hb : β ∈ Set.Icc (1/2:ℝ) 2)
    (h : α ≤ β) :
    (β-α)*((response W n f 1 - response W n f (1/2))/64) ≤
      response W n f β - response W n f α := by
  unfold response
  rw [← Law.mean_sub,div_eq_mul_inv,← Law.mean_mul_const,← Law.mean_const_mul,
    ← Law.mean_sub]
  apply Law.mean_mono
  intro x
  simp only [one_mul,mul_assoc,← div_eq_mul_inv]
  exact gauge_lower _ ha hb h

theorem gauge_lipschitz (ha : |α| ≤ 1) (x y : ℝ) :
    |Restart.gauge (α*x) - Restart.gauge (α*y)| ≤ |x-y| := by
  rw [Restart.gauge_eq,Restart.gauge_eq,sub_sub_sub_cancel_left,← sub_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
  have h := Restart.reciprocal_change (α*y) (α*x)
  rw [← mul_sub,abs_mul,abs_sub_comm y x] at h
  linarith only [h.trans (mul_le_of_le_one_left (abs_nonneg _) ha), abs_nonneg (x-y)]

theorem normalized (ν : CriticalState) (p : NormalizationTest) {b : ℝ} (hb : 0 < b)
    (f : RealTest) (α : ℝ) :
    reading (normalizedFieldLaw ν p b) (α • f) =
      ∫ σ, Restart.gauge (α * normalizedMagnetization ν p b σ f) ∂ν.val.toMeasure := by
  have hm : Continuous (fun ω : TemperedField => Restart.gauge (ω (α • f))) :=
    gauge_continuous.comp (continuous_eval_const _)
  rw [reading_eq, normalizedFieldLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (Sampling.normalized_continuous ν p hb).measurable.aemeasurable
      hm.measurable.aestronglyMeasurable]
  simp only [map_smul,smul_eq_mul]

theorem error (W : Allowed P s) (hn : 0 < n)
    (hr : r + 1/(2*n:ℝ) < 1/2) (hf : tsupport ⇑f ⊆ Metric.closedBall 0 r)
    (ha : |α| ≤ 1) :
    |response W n f α - reading (normalizedFieldLaw ν p ((s*n:ℕ):ℝ)⁻¹) (α • f)| ≤
      absError ν p s n W.copies P.menu.mark f (W.referenceGain n) := by
  let q := entries W.copies n
  let u := fun x => W.referenceGain n * U n f P.menu.mark x
  let v := target ν p (s*n) f
  let g := fun z => Restart.gauge (α*z)
  have hs := W.pos
  have hv : SpinLocal (Response.Block.panel s n) (fun σ => g (v σ)) :=
    fun σ τ h => congrArg g (target_local ν p hs hn hr hf σ τ h)
  have hq := q.mean_local (fun x => g (u x))
  have he := error_local ν p hs hn hr hf W.copies P.menu.mark (W.referenceGain n) (fun z => |z|)
  rw [response,Instrument.law_mean, normalized ν p (by positivity)]
  simp only [mul_assoc]
  refine (congrArg abs (integral_sub (hq.integrable ν.val) (hv.integrable ν.val)).symm).trans_le ?_
  apply abs_integral_le_integral_abs.trans
  refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (he.integrable ν.val)
    (.of_forall fun σ => ?_)
  change |(q.kernel σ).mean (fun x => g (u x)) - g (v σ)| ≤ _
  rw [← (q.kernel σ).mean_const (g (v σ)), ← Law.mean_sub]
  exact ((q.kernel σ).abs_mean_le _).trans
    ((q.kernel σ).mean_mono fun x => gauge_lipschitz ha (u x) (v σ))

theorem uniform (P : Protocol ν p) (hr : r < 1/2) (hf : tsupport ⇑f ⊆ Metric.closedBall 0 r)
    (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, ∀ W : Allowed P s, ∀ α : ℝ, |α| ≤ 1 →
      |response W n f α - reading (normalizedFieldLaw ν p ((s*n:ℕ):ℝ)⁻¹) (α • f)| ≤ ε := by
  obtain ⟨θ,hθ,h⟩ := P.window_error
  obtain ⟨C,hc,hu⟩ := h r hr f hf
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(-θ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hθ).comp tendsto_natCast_atTop_atTop
  filter_upwards [hu,P.eventually_positive,Response.Block.eventual_margin hr,eventually_gt_atTop 0,
    ht.eventually_le_const (div_pos he hc)] with n h₁ h₂ hm hn hs s W α ha
  have hg := h₂ s W
  apply (error W hn hm hf ha).trans
  apply (h₁ s W _ hg (by linarith)).trans
  rw [div_self hg.ne',sub_self,abs_zero,add_zero,mul_comm]
  exact (le_div_iff₀ hc).mp hs

end UniqueCFT.Report.Probe
end

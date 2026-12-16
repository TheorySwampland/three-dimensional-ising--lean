module

public import UniqueCFT.Lattice.Report.Response.Block.Calibration
public import UniqueCFT.Field.CharacteristicCosine
import UniqueCFT.Lattice.Even.Cosine
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith

/-! Approximation of the physical characteristic function by finite
letter statistics calibrated with their own unconditional variance.
The block ratio can be chosen before the fine scale and the rule. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Filter Mixing QFTModel.Ising3D
open Response.Block (target entries U absError target_local error_local)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {s n : ℕ}
    {r R ε : ℝ} {f : RealTest}

theorem Allowed.cosine_error (W : Allowed P s) (hn : 0 < n)
    (hr : r + 1/(2*n:ℝ) < 1/2) (hf : tsupport ⇑f ⊆ Metric.closedBall 0 r) (t : ℝ) :
    |((entries W.copies n).law ν.val).mean
      (fun x => Real.cos (t * U n f P.menu.mark x)) -
      fieldCosine (normalizedFieldLaw ν p ((s*n:ℕ):ℝ)⁻¹) f| ≤
      absError ν p s n W.copies P.menu.mark f t := by
  let q := entries W.copies n
  let u := fun x => t * U n f P.menu.mark x
  let v := target ν p (s*n) f
  have hs := W.pos
  have hv : SpinLocal (Response.Block.panel s n) (fun σ => Real.cos (v σ)) :=
    fun σ τ h => congrArg Real.cos (target_local ν p hs hn hr hf σ τ h)
  have hq := q.mean_local (fun x => Real.cos (u x))
  have he := error_local ν p hs hn hr hf W.copies P.menu.mark t (fun z => |z|)
  rw [Instrument.law_mean, Sampling.normalized_cosine ν p (by positivity)]
  refine (congrArg abs (integral_sub (hq.integrable ν.val) (hv.integrable ν.val)).symm).trans_le ?_
  apply abs_integral_le_integral_abs.trans
  refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (he.integrable ν.val)
    (.of_forall fun σ => ?_)
  change |(q.kernel σ).mean (fun x => Real.cos (u x)) - Real.cos (v σ)| ≤ _
  rw [← (q.kernel σ).mean_const (Real.cos (v σ)), ← Law.mean_sub]
  exact ((q.kernel σ).abs_mean_le _).trans
    ((q.kernel σ).mean_mono fun x => Real.abs_cos_sub_cos_le (u x) (v σ))

theorem Protocol.cosine_uniform (P : Protocol ν p)
    (hR : R < 1/2) (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 R)
    (hr : r < 1/2) (hf : tsupport ⇑f ⊆ Metric.closedBall 0 r) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, ∀ W : Allowed P s,
      |((entries W.copies n).law ν.val).mean
        (fun x => Real.cos ((Real.sqrt (W.second n))⁻¹ * U n f P.menu.mark x)) -
        fieldCosine (normalizedFieldLaw ν p ((s*n:ℕ):ℝ)⁻¹) f| ≤ ε := by
  obtain ⟨θ,hθ,h⟩ := P.window_error
  obtain ⟨C,hc,hu⟩ := h r hr f hf
  let d := min (ε/(2*C)) 1
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨δ,hδ,_,ha⟩ := P.calibration hR hp hd
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(-θ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hθ).comp tendsto_natCast_atTop_atTop
  filter_upwards [hu,ha,Response.Block.eventual_margin hr,eventually_gt_atTop 0,
    ht.eventually_le_const hd] with n h₁ h₂ hm hn hs s W
  obtain ⟨hg,hv,hw⟩ := h₂ s W
  have h₃ := (hw (W.second n) (by nlinarith) (by nlinarith)).2
  have hb : (Real.sqrt (W.second n))⁻¹ ≤ 2 * W.referenceGain n := by
    apply (div_le_iff₀ hg).mp
    linarith only [(abs_le.mp (h₃.trans (min_le_right _ _))).2]
  apply (W.cosine_error hn hm hf _).trans
  apply (h₁ s W _ (by positivity) hb).trans
  have hx := (le_div_iff₀ (by positivity : 0 < 2*C)).mp (show d ≤ ε/(2*C) from min_le_left _ _)
  exact (mul_le_mul_of_nonneg_left (add_le_add hs h₃) hc.le).trans (by linarith only [hx])

end UniqueCFT.Report
end

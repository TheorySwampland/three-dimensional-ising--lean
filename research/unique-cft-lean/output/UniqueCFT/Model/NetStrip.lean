module

public import UniqueCFT.Model.Net
public import UniqueCFT.Lattice.Strip.Window.Rate
public import UniqueCFT.Selection.Kernel.Limit
import Mathlib.Tactic.Ring

/-!
# Comparing the contact and strip on one magnetic tangent

The separated rectangle trials and the contact trials may be made
after a common extraction. They need only represent this one sequence.
In particular we do not assume joint continuity in the tangent law.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Selection Selection.Loop Entropy.Sweep Entropy.PulseWord.Algebra StripWindow
open Filter Set Real MeasureTheory TopologicalSpace
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {α : ℝ}
    {t : ℕ → ℝ} {μ : FieldLaw} {y x : ℝ} {J : ℝ → ℝ → ℝ → ℝ}

theorem BalancedTangent.extract (h : BalancedTangent ν p α t μ y x)
    {k : ℕ → ℕ} (hk : StrictMono k) :
    BalancedTangent ν p α (t ∘ k) μ y x := by
  have hl := h.late.comp hk.tendsto_atTop
  exact ⟨hl, (isSubsequentialScalingLimit_iff_magneticOrbit hl).mpr
    (h.profile.comp hk.tendsto_atTop), h.straight.comp hk.tendsto_atTop,
    h.strip.comp hk.tendsto_atTop, h.nonnegative, h.order⟩

theorem BalancedTangent.rectangles_shift (h : BalancedTangent ν p α t μ y x)
    (hr : FixedRectangles (planeEntropy ν) J (fun n => exp (t n))) (s : ℝ) :
    Tendsto (fun n => pairLog (planeEntropy ν) (t n + s)) atTop
      (𝓝 (exp s * canonicalRate J (2 * exp s))) := by
  have hu := planeStrip_canonical ν (tendsto_exp_atTop.comp h.late)
    tendsto_const_nhds (mul_pos two_pos (exp_pos s)) hr
  apply (hu.const_mul (exp s)).congr
  intro n
  simp only [Function.comp_apply, pairLog, exp_add,
    show exp (t n) * (2*exp s) = 2*(exp (t n)*exp s) by ring]
  ring

theorem BalancedTangent.rectangles_integral (h : BalancedTangent ν p α t μ y x)
    (hα : 0 < α) (hr : FixedRectangles (planeEntropy ν) J (fun n => exp (t n))) :
    (∫⁻ s, ENNReal.ofReal (timeKernel α s) *
      ENNReal.ofReal (exp s * canonicalRate J (2 * exp s))) = ENNReal.ofReal x := by
  obtain ⟨_, _, hb⟩ := planePairLog_bounds ν
  exact tendsto_nhds_unique
    (timeMeasure.smooth_limit hα (continuous_planePairLog ν).measurable hb
      (h.rectangles_shift hr)) (ENNReal.tendsto_ofReal h.strip)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}

/-- Only the selected sequence is used to compare the two sides. -/
theorem BalancedTangent.net_saturation_of_rectangles (h : BalancedTangent ν p α t μ y x)
    (hα : 0 < α) (hr : FixedRectangles (planeEntropy ν) J (fun n => exp (t n)))
    (v : Vacuum Ω) (ht : NetComparison Ω M t (canonicalRate J)) :
    y = x ∧ NetSaturation Ω M (canonicalRate J) := by
  obtain ⟨_, _, hb⟩ := planePairLog_bounds ν
  have hn (s : ℝ) : 0 ≤ exp s * canonicalRate J (2 * exp s) :=
    ge_of_tendsto (h.rectangles_shift hr s) (.of_forall fun n => (hb _).1)
  obtain ⟨he, hg⟩ := h.saturates_of_integral hα hn (h.rectangles_integral hα hr)
    (h.reverse_comparison (i := fun _ => canonicalRate J) hα v ht)
  refine ⟨he, ae_exp_iff.mp ?_⟩
  filter_upwards [h.arm_comparison (i := fun _ => canonicalRate J) hα v ht, hg] with s hs hsu
  refine saturatedDisk_of_upper v hs.1 hs.2.row ?_
  rw [hsu, mul_div_cancel_left₀ _ (exp_pos _).ne']

/-- A common subsequence suffices even if no comparison has been
constructed on the initially selected magnetic sequence. -/
theorem BalancedTangent.net_saturation_of_trials (h : BalancedTangent ν p α t μ y x)
    (hα : 0 < α) {k : ℕ → ℕ} (hk : StrictMono k) {K : ℕ → ℝ}
    (hm : Matched (fun n => exp (t (k n))) K)
    (hw : Trials Ω M K) (hc : Rigid Ω M) (v : Vacuum Ω)
    (ht : NetComparison Ω M (t ∘ k) (canonicalRate (reading Ω M))) :
    y = x ∧ NetSaturation Ω M (canonicalRate (reading Ω M)) :=
  (h.extract hk).net_saturation_of_rectangles hα
    (hw.fixedRectangles ν hm (hc.values v.unit)) v ht

end UniqueCFT
end

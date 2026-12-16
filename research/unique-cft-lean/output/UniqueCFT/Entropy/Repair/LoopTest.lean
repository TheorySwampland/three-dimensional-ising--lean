module

public import UniqueCFT.Entropy.Repair.Bounds

/-! All eight tests for the original loop. The entropy transfer is
recovered from exact balance after the seven scalar readings have
been proved measurable and bounded at fixed mesh. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Sweep MeasureTheory Filter Set Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Finset Site → ℝ} {M C η : ℝ} {N R r β H : Ω → ℝ} {I : ℝ → ℝ → ℝ → ℝ}

theorem loop_test [IsFiniteMeasure μ] (h : StripEntropy S M) (g : ForceControl I η C)
    (hN : Observed μ N) (hR : Observed μ R) (hr : Observed μ r) (hb : Observed μ β)
    (hH : Observed μ H) (hn : ∀ x, 0 < N x) (hp : ∀ x, 0 < r x)
    (hg : ∀ x, r x ≤ 2 * R x) (h₀ : ∀ x, 0 ≤ β x) (hπ : ∀ x, β x ≤ π)
    (he : ∀ᵐ x ∂μ, β x ∈ Ioc 0 η) :
    ∃ m, LoopTest μ
      (fun x => (loop h (hn x) (hp x) (hg x) (h₀ x) (hπ x) I (H x)).read) m := by
  let q := fun x => loop h (hn x) (hp x) (hg x) (h₀ x) (hπ x) I (H x)
  have hu (x : Ω) : 0 < R x := by linarith only [hp x, hg x]
  have hv (x : Ω) : 0 < R x + 2*r x := by linarith only [hp x,hu x]
  have hd := hR.add hr
  have hx := hR.add ((Observed.const μ 2).mul hr)
  have h₁ := hN.mul hR
  have h₂ := hN.mul hr
  have h₃ := hN.mul hx
  apply LoopMeasurement.test_of_observed (q := q)
    (fun x => loop_balance h (hn x) (hp x) (hg x) (h₀ x) (hπ x) I (H x))
  · exact hd.mul (hN.mul ((h₂.mul (h.observed_root h₂.measurable)).sub
      (Observed.const μ (stripCeiling S / 2))))
  · apply (hd.mul (ArcLoop.capAverage h hN hR.measurable hr hb measurable_id')).congr
    intro x
    change _ = (R x + r x) * angleAverage (q x).upper
    congr 2
    funext ψ
    simp only [q, loop, LoopSweep.read, LoopSweep.cap, Cap.upper, ArcLoop.measureLoop,
      intervalIntegral.integral_of_le (div_nonneg (h₀ x) two_pos.le)]
    rfl
  · have hl : Measurable (fun x : ℝ => π - x) := measurable_const.sub measurable_id'
    apply (hd.mul (ArcLoop.capAverage h hN hR.measurable hr hb hl)).congr
    intro x
    change _ = (R x + r x) * angleAverage (q x).lower
    congr 2
    funext ψ
    simp only [q, loop, LoopSweep.read, LoopSweep.cap, Cap.lower, ArcLoop.measureLoop,
      intervalIntegral.integral_of_le (div_nonneg (h₀ x) two_pos.le)]
    rfl
  · apply (g.observed h₁ h₂ hb.measurable (fun x => mul_pos (hn x) (hu x))
      (fun x => mul_pos (hn x) (hp x)) he).congr
    intro x
    change _ = (R x + r x) * (N x * I (N x * R x) (N x * r x) (β x))
    ring
  · apply (g.observed h₃ h₁ hb.measurable (fun x => mul_pos (hn x) (hv x))
      (fun x => mul_pos (hn x) (hu x)) he).congr
    intro x
    change _ = 2 * (R x + r x) * (N x * I (N x * (R x + 2*r x)) (N x * R x) (β x))
    ring
  · exact hd.mul hH
  apply ((h.observed_disk h₁ (fun x => mul_pos (hn x) (hu x))).add
    (h.observed_disk h₃ (fun x => mul_pos (hn x) (hv x)))).congr
  intro x
  change _ = (q x).bR + (q x).bx
  unfold q
  rw [loop_inner, loop_outer]

end UniqueCFT.Entropy.Repair
end

module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Side.Mollify
public import StressTensor.IsingIII.WardCharge.Observable.Local.Side.Circle.Main
public import StressTensor.IsingIII.WardCharge.Observable.Local.Side.Vertical.Main
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local jump formula across the time diameter of a spacelike side.
Only the derivative has matching distributional boundary values. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Side

open Filter MeasureTheory Complex Metric
open scoped Topology

variable {F G : ℂ → ℂ} {R a : ℝ}

private theorem small_bumps (hr : 0 < R) :
    ∃ b : ℕ → ContDiffBump (0 : ℝ), (∀ n, (b n).rOut ≤ R / 4) ∧
      Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := by
  let r (n : ℕ) := (R / 4) / ((n : ℝ) + 1)
  have hpos (n : ℕ) : 0 < r n := by unfold r; positivity
  refine ⟨fun n => ⟨r n / 2, r n, half_pos (hpos n), half_lt_self (hpos n)⟩, ?_, ?_⟩
  · intro n
    exact div_le_self (by positivity : 0 ≤ R / 4) (by simp : 1 ≤ (n : ℝ) + 1)
  change Tendsto r atTop (𝓝 0)
  simpa only [r, ← mul_div_assoc, mul_one, mul_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (R / 4)

/-- A common distributional edge and an arbitrary inverse polynomial
bound give a holomorphic extension on the quarter-sized disk. -/
theorem Regular.extension (h : Regular G R) (hg : DifferentiableOn ℂ G (offAxis R)) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 (R / 4)) ∧
      ∀ z : ℂ, ‖z‖ < R / 4 → z.im ≠ 0 → H z = G z := by
  obtain ⟨b, hb, ht⟩ := small_bumps h.pos
  choose u hu he using fun n => h.average_extension hg (hb n)
  obtain ⟨C, N, hc, hbound⟩ := h.growth
  rw [show R / 4 = R / 2 / 2 by ring]
  refine extend_of_limit (N := N) (half_pos h.pos) hc hu ?_ ?_
  · intro n z hz hn
    rw [he n z ⟨hz, hn⟩]
    exact average_bound (hb n) hbound ⟨hz, hn⟩
  intro z hz hn
  exact (tendsto_average hg hb ht (z := z) ⟨hz, hn⟩).congr fun n => (he n z ⟨hz, hn⟩).symm

/-- A compact continuous real test of mass one reads the jump of the
primitive. The vertical integral is well defined independently of the
value assigned to the derivative at zero. -/
theorem jump (hG : Regular G R)
    (hd : ∀ z : ℂ, ‖z‖ < R → z.im ≠ 0 → HasDerivAt F (G z) z)
    (ha : 0 < a) (har : a < R / 4)
    {h : ℝ → ℝ} (hc : Continuous h) (hs : HasCompactSupport h)
    (hw : ∀ t ∈ tsupport h, |t| < R / 4) (hu : (∫ t, h t) = 1) :
    IntervalIntegrable (fun τ : ℝ => G ((τ : ℂ) * I)) volume (-a) a ∧
    Tendsto (fun ε : ℝ => I * ∫ t : ℝ, h t •
      (F ((t : ℂ) - ε * I) - F ((t : ℂ) + ε * I))) (𝓝[>] 0)
      (𝓝 (I * (F (-(a : ℂ) * I) - F ((a : ℂ) * I)) -
        ∫ τ : ℝ in -a..a, G ((τ : ℂ) * I))) := by
  obtain ⟨H, hh, he⟩ := hG.extension (holomorphic_of_deriv hd)
  have hlt : R / 4 < R := by linarith only [hG.pos]
  exact jump_of_extension ha har (fun z hz => hd z (hz.trans hlt)) hh he hc hs hw hu

end StressTensor.IsingIII.WardCharge.Observable.Local.Side
end

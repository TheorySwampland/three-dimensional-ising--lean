module

public import UniqueCFT.Entropy.Pulse.Short.PeriodProfile
public import UniqueCFT.Entropy.Pulse.Short.PeriodScale
import Mathlib.Tactic.Positivity

/-! The signed cost of every fixed-length straight word is uniformly
little-o of the step size. The small-scale series controls the dyadic
width chosen inside the two stationary shoulders. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Short

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra
open Filter Set
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H} {R : ℝ}
open Geometry.Pulse.Short PulseWord MeasureTheory


variable [TopologicalSpace.SeparableSpace H] {r : RailSchedule N Ω R}
    {v : Vacuum Ω} {G : ℝ → ℝ}

/-- One error works for all straight paths with the given length cap,
including paths involving flat strokes. -/
theorem Budget.short_words (b : Budget r v G) (hR : 0 < R) {τ k : ℝ}
    (ht : 0 < τ) (_ht' : τ < 1/4) (hk : R*|k| < 1) (B : ℕ) :
    ∃ e : ℝ → ℝ, Tendsto (fun h => e h / h) (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ h in 𝓝[>] 0, ∀ (s : Speed R h τ k) (w : PulseWord.Path),
        Path.Straight w → (Path.endpoint w).length ≤ B →
        |(r.scale v s).signed w| ≤ e h := by
  have ha := mul_pos two_pos hR
  obtain ⟨n,hn,hd⟩ := Period.dyadic ha ht
  let κ := |k|/(1-R*|k|)
  let M := 8*(B : ℝ)^3*κ/τ^2
  let ρ := fun h => 2*R/2^(n h)
  have hκ : 0 ≤ κ := div_nonneg (abs_nonneg k) (sub_nonneg.mpr hk.le)
  refine ⟨fun h => M*(G (ρ h)/2^(n h))*h, ?_, ?_⟩
  · have h₁ := (b.small.tendsto_atTop_zero.comp hn).const_mul M
    rw [mul_zero] at h₁
    apply h₁.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (mul_div_cancel_right₀ _ (ne_of_gt hh)).symm
  have h0 : Tendsto (fun h : ℝ => τ*h) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (show Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) from
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul τ
  have h₂ : Tendsto (fun h : ℝ => (τ*h)^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using h0.pow 2
  filter_upwards [hd, h0.eventually_le_const ha,
    h₂.eventually_le_const (mul_pos (mul_pos ha (sub_pos.mpr hk)) ha)] with h hh hs hw
  intro s w hw' hlen
  have hp : 0 < ρ h := div_pos ha (by positivity)
  have hl : duration h w ≤ B*h :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) s.step.le
  have hL := duration_nonneg s.step.le w
  refine (b.word_cost s hw' hp hh.1 (hh.1.trans hs)
    ((pow_le_pow_left₀ hp.le hh.1 2).trans hw) ⟨n h,rfl⟩).trans ?_
  refine le_trans ?_ (Period.scale_estimate (Nat.cast_nonneg B) ha ht s.step
    (b.nonneg (ρ h)) hκ (n := n h) (ρ := ρ h) rfl hh.2)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul hl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hl 2) hκ)
      (mul_nonneg hκ (sq_nonneg _)) (hL.trans hl)) two_pos.le)
    (div_nonneg (b.nonneg _) (mul_pos ha hp).le)

theorem Budget.period (b : Budget r v G) (hR : 0 < R) {τ k : ℝ} (ht : 0 < τ)
    (ht' : τ < 1/4) (hk : R*|k| < 1) :
    ∃ e : ℝ → ℝ, Tendsto (fun h => e h / h) (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ h in 𝓝[>] 0, ∀ s : Speed R h τ k,
        |(r.scale v s).signed (Path.pulses PulseWord.period)| ≤ e h := by
  obtain ⟨e,he,h⟩ := b.short_words hR ht ht' hk 4
  exact ⟨e,he,h.mono fun _ hh s => hh s _ Path.straight_period (by decide)⟩

end UniqueCFT.Entropy.Pulse.Short
end

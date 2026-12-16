module

public import UniqueCFT.Entropy.Pulse.Short.PeriodSigned

/-! The two profiles start with vanishing derivative, so their heights
are bounded by the square of the total duration. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Short

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra
open Filter Set
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H} {R : ℝ}
open Geometry.Pulse.Short PulseWord MeasureTheory


variable {h τ k ρ : ℝ} {w : PulseWord.Path}

theorem height (s : Speed R h τ k) (w : PulseWord.Path)
    {x : ℝ} (hx : x ∈ Ioo 0 (duration h w)) :
    |s.upperProfile w x| ≤ |k|/(1-R*|k|) * (duration h w)^2 ∧
    |s.lowerProfile w x - 2*R| ≤ |k|/(1-R*|k|) * (duration h w)^2 := by
  have h0 := (mul_pos s.shoulder s.step).le
  have hp := s.profiles_before w h0
  have hb := (before k w s.step s.shoulder s.short h0).1
  have h₁ : (s.top w).symm 0 = 0 :=
    (s.top w).symm_apply_eq.mpr (s.position_before w _ h0).symm
  have h₂ : (s.bottom w).symm 0 = 0 :=
    (s.bottom w).symm_apply_eq.mpr (s.position_before w _ h0).symm
  have hu := s.upper_error w 0 x
  have hv := s.lower_error w 0 x
  simp only [h₁, h₂, hp.1, hp.2, hb, mul_zero, sub_zero] at hu hv
  have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hx.2.le 2)
    (div_nonneg (abs_nonneg k) (sub_nonneg.mpr s.subluminal.le))
  exact ⟨hu.trans hq,hv.trans hq⟩

variable [TopologicalSpace.SeparableSpace H] {r : RailSchedule N Ω R}
    {v : Vacuum Ω} {G : ℝ → ℝ}

theorem Budget.word_cost (b : Budget r v G) (s : Speed R h τ k)
    (hw : Path.Straight w) (hp : 0 < ρ) (ht : ρ ≤ τ*h)
    (hs : ρ ≤ 2*R) (hn : ρ^2 ≤ (2*R)*(1-R*|k|)*(2*R))
    (hρ : ∃ n : ℕ, ρ = (2*R)/2^n) :
    |(r.scale v s).signed w| ≤ G ρ / ((2*R)*ρ) *
      (2 * (duration h w * (|k|/(1-R*|k|) * (duration h w)^2))) := by
  let i : Rails.GuardedPair (2*R) (duration h w) :=
    (r.scale v s).reference (duration_nonneg s.step.le w)
  let j : Rails.GuardedPair (2*R) (duration h w) := (r.scale v s).profile hw
  let d : Tracks i.val (1-R*|k|) (τ*h) := flatTracks i rfl rfl
    (sub_pos.mpr s.subluminal) (sub_le_self _ (mul_nonneg s.radius.le (abs_nonneg _)))
    (mul_pos s.shoulder s.step)
  let e : Tracks j.val (1-R*|k|) (τ*h) := (Packet.empty s hw).tracks rfl
  rw [Normalization.signed, dite_eq_left hw]
  exact b.short_signed (i := i) (j := j) d rfl rfl e hp ht hs hn hρ fun _ hx => height s w hx

end UniqueCFT.Entropy.Pulse.Short
end

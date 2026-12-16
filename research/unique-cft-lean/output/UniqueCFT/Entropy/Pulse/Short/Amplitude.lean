module

public import UniqueCFT.Entropy.Pulse.Short.PeriodProfile
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Uniform amplitude of a horizontal word. Endpoints are fixed in each
transverse coordinate, so both inverse images stay inside the full time
interval even for speeds arbitrarily close to the limiting speed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Short

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short PulseWord PulseWord.Algebra Set

variable {R h τ k x u ρ : ℝ} {w : Path}

private theorem frame_height (s : Speed R h τ k) (hw : Path.Straight w)
    (hx : x ∈ Ioo 0 (duration h w)) (hu : |u| ≤ R) :
    let a := (s.position w hu).symm x
    |pathDrift h τ k w a + u*(pathBend h τ k w a)^2| ≤ 2/R*(duration h w)^2 := by
  let a := (s.position w hu).symm x
  have hR := s.radius
  have hp := (mul_pos s.shoulder s.step).le
  have ha : 0 ≤ a := by
    rw [show a = (s.position w hu).symm x from rfl, OrderIso.le_symm_apply,
      s.position_before w hu hp]
    exact hx.1.le
  have hb : a ≤ duration h w := by
    rw [show a = (s.position w hu).symm x from rfl, OrderIso.symm_apply_le,
      s.position_after hw hu (sub_le_self _ hp)]
    exact hx.2.le
  obtain ⟨hz,hd⟩ := before k w s.step s.shoulder s.short hp
  have hc := quadratic_error (hasDerivAt_pathDrift h τ k w)
    (fun p q => pathBend_sub_le k w p q s.step s.shoulder s.short) 0 a
  have hn := pathBend_sub_le k w a 0 s.step s.shoulder s.short
  simp only [hz,hd,mul_zero,sub_zero,abs_of_nonneg ha] at hc hn
  have hk : |k| ≤ 1/R := (le_div_iff₀' hR).mpr s.subluminal.le
  have hm := mul_le_mul hu (pow_le_pow_left₀ (abs_nonneg _)
    (hn.trans (mul_le_mul_of_nonneg_right hk ha)) 2) (sq_nonneg _) hR.le
  rw [← abs_pow,← abs_mul] at hm
  refine (abs_add_le _ _).trans ((add_le_add
    (hc.trans (mul_le_mul_of_nonneg_right hk (sq_nonneg _))) hm).trans ?_)
  exact (show (1/R)*a^2 + R*((1/R)*a)^2 = 2/R*a^2 by field_simp; ring).le.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hb 2) (by positivity))

theorem uniform_height (s : Speed R h τ k) (hw : Path.Straight w)
    (hx : x ∈ Ioo 0 (duration h w)) :
    |s.upperProfile w x| ≤ 2/R*(duration h w)^2 ∧
    |s.lowerProfile w x - 2*R| ≤ 2/R*(duration h w)^2 := by
  refine ⟨frame_height s hw hx (abs_of_pos s.radius).le, ?_⟩
  have hh := frame_height s hw hx (u := -R) (by rw [abs_neg,abs_of_pos s.radius])
  simp only [Speed.lowerProfile,Speed.bottom,sub_sub]
  simp only [neg_mul,← sub_eq_add_neg] at hh
  convert hh using 2
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {Ω : H} {N : Net H}
    {r : RailSchedule N Ω R} {v : Vacuum Ω} {G : ℝ → ℝ}

theorem Budget.uniform_word_cost (b : Budget r v G) (s : Speed R h τ k)
    (hw : Path.Straight w) (hp : 0 < ρ) (ht : ρ ≤ τ*h)
    (hs : ρ ≤ 2*R) (hn : ρ^2 ≤ (2*R)*(1-R*|k|)*(2*R))
    (hρ : ∃ n : ℕ, ρ = (2*R)/2^n) :
    |(r.scale v s).signed w| ≤ G ρ / ((2*R)*ρ) *
      (2*(duration h w*(2/R*(duration h w)^2))) := by
  let i : Rails.GuardedPair (2*R) (duration h w) :=
    (r.scale v s).reference (duration_nonneg s.step.le w)
  let j : Rails.GuardedPair (2*R) (duration h w) := (r.scale v s).profile hw
  let d : Tracks i.val (1-R*|k|) (τ*h) := flatTracks i rfl rfl
    (sub_pos.mpr s.subluminal) (sub_le_self _ (mul_nonneg s.radius.le (abs_nonneg _)))
    (mul_pos s.shoulder s.step)
  let e : Tracks j.val (1-R*|k|) (τ*h) := (Packet.empty s hw).tracks rfl
  rw [Normalization.signed,dite_eq_left hw]
  exact b.short_signed (i := i) (j := j) d rfl rfl e hp ht hs hn hρ fun _ hx =>
    uniform_height s hw hx

end UniqueCFT.Entropy.Pulse.Short
end

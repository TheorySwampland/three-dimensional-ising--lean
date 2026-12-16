module

public import UniqueCFT.Entropy.Pulse.Short.Closure
public import UniqueCFT.Entropy.Pulse.Short.Path
public import UniqueCFT.Entropy.Pulse.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A linear bound on the signed cost of every straight-ended path,
including paths that contain flat four-step pieces. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Short

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short PulseWord.Algebra MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {Ω : H} {N : Net H} {R : ℝ}
    {r : RailSchedule N Ω R} {v : Vacuum Ω} {G : ℝ → ℝ}
    {L m δ U C : ℝ} {n : ℕ} {i j : Rails.GuardedPair (2*R) L} {f : ℝ → ℝ}

open PulseWord

private theorem duration_le {h : ℝ} (hh : 0 < h) (w : Path) :
    duration h w ≤ 4*h*w.length := by
  have he : (Path.endpoint w).length ≤ 4*w.length := by
    induction w with
    | nil => simp [Path.endpoint,Path.horizontal]
    | cons i w ih =>
      cases i <;> simp only [Path.endpoint,Path.join,Path.step,Path.horizontal,
        List.length_cons] <;> omega
  have ht : ((Path.endpoint w).length : ℝ) ≤ 4*w.length := by exact_mod_cast he
  exact (mul_le_mul_of_nonneg_right ht hh.le).trans_eq (by ring)

namespace Budget

theorem linear_bill (b : Budget r v G) (hR : 0 < R) (n : ℕ) (hc : 0 ≤ C) (δ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 0 ≤ L → bill R G n L L C δ ≤ K*(1+L) := by
  let A := total R G n / ((2*R)/2^n) * 4 +
    (128+192*C)/fraction n / ((2*R)*2^n) * total R G n
  let B := endFee R G n C δ
  refine ⟨|A|+|B|,by positivity,fun L hL => ?_⟩
  have h := mul_le_mul_of_nonneg_left (b.tail_bound hR n hL)
    (show 0 ≤ (128+192*C)/fraction n from div_nonneg (by positivity) (fraction_pos _).le)
  have hu : bill R G n L L C δ ≤ A*L+B := by
    unfold bill
    refine (add_le_add (add_le_add le_rfl h) le_rfl).trans_eq ?_
    unfold A B total
    ring
  refine hu.trans ?_
  have hm := mul_le_mul_of_nonneg_right (le_abs_self A) hL
  linarith only [hm,le_abs_self B,abs_nonneg A,mul_nonneg (abs_nonneg B) hL]

variable {h τ k : ℝ}

theorem coarse (b : Budget r v G) (s : Speed R h τ k) {n : ℕ}
    (he : fraction n = 1-R*|k|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Path, Path.Straight w →
      |(r.scale v s).signed w| ≤ C * (1 + w.length : ℝ) := by
  obtain ⟨δ,hd,ha,hm,hw,hδ⟩ := choose_width s.radius n (mul_pos s.shoulder s.step)
  have hc := (reserve_pos (mul_pos two_pos s.radius) (fraction_pos n) (le_refl (0:ℝ))).le
  obtain ⟨K,hK,hB⟩ := b.linear_bill s.radius n hc δ
  have hh := s.step
  refine ⟨K*(1+4*h),by positivity,fun w hp => ?_⟩
  let j := (r.scale v s).reference (duration_nonneg hh.le w)
  let t : Tracks (s.guardedPair hp).val (fraction n) (τ*h) := (Packet.empty s hp).tracks he
  have hu := b.absolute t (j := j) rfl rfl hd ha hm hw hδ
  rw [Normalization.signed,dite_eq_left hp]
  refine hu.trans ((hB _ (duration_nonneg hh.le w)).trans ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK
  linarith only [duration_le hh w,hh,Nat.cast_nonneg (α := ℝ) w.length]

theorem linear (b : Budget r v G) (s : Speed R h τ k) {n : ℕ}
    (he : fraction n = 1-R*|k|) :
    ∃ C, Path.LinearCap (r.scale v s).signed C := by
  obtain ⟨C,hC,hb⟩ := b.coarse s he
  exact ⟨C,hC,fun w hw => by
    simpa only [Path.pulses,List.length_map] using hb _ (Path.straight_pulses hw)⟩

end Budget
end UniqueCFT.Entropy.Pulse.Short
end

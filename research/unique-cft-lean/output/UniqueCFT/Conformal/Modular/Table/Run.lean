module

public import UniqueCFT.Conformal.Modular.Table.Rest
public import UniqueCFT.Entropy.Pulse.Run
import Mathlib.Tactic.Linarith

/-! A straight word with a long first positive run. Reversals on the
rest of the word may have arbitrarily large inverse speeds. The chosen
point still has uniformly controlled inverse displacements. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table

open Geometry.Pulse Entropy.Pulse Entropy.PulseWord Set

variable {R h τ k t l : ℝ} (s : Speed R h τ k) {w : Path} {m : ℕ}

include s in
theorem first_bend (v : Path) (hk : 0 ≤ k) (m : ℕ) :
    MonotoneOn (pathBend h τ k (List.replicate m (.pulse true) ++ v))
      (Icc 0 (m * h)) := by
  have he (x : ℝ) (hx : x ∈ Icc 0 (m * h)) :
      pathBend h τ k (List.replicate m (.pulse true) ++ v) x = k * bend h τ 1 x := by
    rw [pathBend_append, duration_run, pathBend_before _ _ s.step s.shoulder s.short
      ((sub_nonpos.mpr hx.2).trans (mul_pos s.shoulder s.step).le), add_zero,
      (trajectory_run k m true s.step s.shoulder s.short hx).1]
    exact bend_unit h τ k x
  intro x hx y hy hxy
  rw [he x hx, he y hy]
  exact mul_le_mul_of_nonneg_left
    (sub_nonneg.mp (bend_unit_sub s.step s.shoulder s.short hxy).1) hk

/-- A central third cut in a positive run of at least one quarter of
the whole duration has a uniform inverse displacement constant. -/
theorem first_displacement (hw : Path.Straight w)
    (hm : MonotoneOn (pathBend h τ k w) (Icc 0 l))
    (hL : duration h w ≤ 4 * l) (ht : t ∈ Icc 0 (2 * l / 3)) (a : ℝ) :
    |a - t| ≤ 13 * |s.top w a - s.top w t| := by
  have ht' : t ∈ Icc 0 l := ⟨ht.1, by linarith [ht.1, ht.2]⟩
  have hj := (mul_pos s.shoulder s.step).le
  have h₀ : s.top w 0 = 0 := s.position_before w _ hj
  have h₁ : s.top w (duration h w) = duration h w :=
    s.position_after hw _ (sub_le_self _ hj)
  have hinc {u v : ℝ} (hu : u ∈ Icc 0 l) (hv : v ∈ Icc 0 l) (huv : u ≤ v) :
      v - u ≤ s.top w v - s.top w u := by
    rw [s.top_apply, s.top_apply]
    linarith only [mul_le_mul_of_nonneg_left (hm hu hv huv) s.radius.le]
  have hpos := abs_nonneg (s.top w a - s.top w t)
  have hu := le_abs_self (s.top w a - s.top w t)
  have hd := neg_le_abs (s.top w a - s.top w t)
  rcases le_total a t with ha | ha
  · rw [abs_of_nonpos (sub_nonpos.mpr ha)]
    rcases le_total 0 a with hz | hz
    · linarith only [hinc ⟨hz, ha.trans ht'.2⟩ ht' ha, hpos, hd]
    · have hₐ : s.top w a = a := s.position_before w _ (hz.trans hj)
      linarith only [hinc ⟨le_rfl, ht'.1.trans ht'.2⟩ ht' ht'.1, h₀, hₐ, hpos, hd]
  rw [abs_of_nonneg (sub_nonneg.mpr ha)]
  rcases le_total a l with hl | hl
  · linarith only [hinc ht' ⟨ht.1.trans ha, hl⟩ ha, hpos, hu]
  have hq : l ≤ 3 * |s.top w a - s.top w t| := by
    linarith only [hinc ht' ⟨ht'.1.trans ht'.2, le_rfl⟩ ht'.2, ht.2, hu, (s.top w).monotone hl]
  rcases le_total a (duration h w) with hx | hx
  · linarith only [hx, hL, hq, ht.1, hpos]
  have hₐ : s.top w a = a := s.position_after hw _ ((sub_le_self _ hj).trans hx)
  rcases le_total t (duration h w) with hs | hs
  · linarith only [hu, hₐ, (s.top w).monotone hs, h₁, hL, hq, ht.1]
  have hₜ : s.top w t = t := s.position_after hw _ ((sub_le_self _ hj).trans hs)
  linarith only [hu, hₐ, hₜ, hpos]

theorem first_lower {v : Path} (hk : 0 ≤ k)
    (hw : Path.Straight (List.replicate m (.pulse true) ++ v))
    (hL : duration h (List.replicate m (.pulse true) ++ v) ≤ 4 * (m * h))
    (ht : t ∈ Icc 0 (2 * (m * h) / 3)) (y : ℝ) :
    -(R⁻¹ * 13 ^ 2) * (1 + y ^ 2) ≤
      rest s (List.replicate m (.pulse true) ++ v) t y :=
  rest_lower s _ (first_displacement s hw (first_bend s v hk m) hL ht) y

end UniqueCFT.Modular.Table
end

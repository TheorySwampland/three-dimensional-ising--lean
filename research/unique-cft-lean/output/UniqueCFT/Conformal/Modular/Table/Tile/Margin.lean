module

public import UniqueCFT.Conformal.Modular.Table.Pulse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a subluminal cut the upper edge stays quadratically below the
tangent parabola of the terminal disk. The margin applies to the whole
trajectory, with an explicit constant depending only on the speed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table.Tile

open Geometry.Pulse Geometry.Wedge Geometry.RayCut Entropy.Pulse Entropy.PulseWord Set

variable {R h τ k : ℝ} (s : Speed R h τ k)

def slack (R k : ℝ) := (1 - R * |k|) / (4*R)

include s in
theorem slack_pos : 0 < slack R k :=
  div_pos (sub_pos.mpr s.subluminal) (mul_pos (by norm_num) s.radius)

theorem rest_margin (w : Path) (t y : ℝ) :
    rest s w t y + slack R k * y ^ 2 ≤ y ^ 2 / (2*R) := by
  let b := pathBend h τ k w
  let c := pathDrift h τ k w
  have hR := s.radius
  obtain ⟨a, ha⟩ := (s.top w).surjective (y + s.top w t)
  have he : y = s.top w a - s.top w t := by rw [ha, add_sub_cancel_right]
  have hq : rest s w t y = c a - c t - 2 * (a-t) * b t + R*(b a-b t)^2 := by
    rw [rest, ← ha, s.upperProfile_top, s.upperProfile_top, he, s.top_apply, s.top_apply]
    unfold b c
    ring
  have hr := ridge_lower hR (hasDerivAt_pathDrift h τ k w)
    (fun x y => pathBend_sub_le k w x y s.step s.shoulder s.short) a t
  have hx : y = a - t + R*(b a - b t) := by
    rw [he, s.top_apply, s.top_apply]
    unfold b
    ring
  have hy : y ^ 2 ≤ 2 * ((a-t)^2 + R^2*(b a-b t)^2) := by
    rw [hx]
    linarith only [sq_nonneg (a-t-R*(b a-b t))]
  have he' : y ^ 2 - 2*R*rest s w t y = ridgeExcess R b c a t := by
    rw [hq,hx,ridgeExcess]
    ring
  have hm := mul_le_mul_of_nonneg_left hy (sub_pos.mpr s.subluminal).le
  change (1 - R*|k|)*((a-t)^2 + R^2*(b a-b t)^2) ≤ ridgeExcess R b c a t at hr
  rw [← he'] at hr
  rw [slack]
  field_simp
  linarith only [hm,hr]

/-- For a sufficiently long run the whole perturbation is free at
the terminal disk. -/
theorem margin_long (m : ℕ) (F : Profile)
    (hc : ∀ x, F x ≤ R/8)
    (hs : ∀ x, F x ≠ 0 → x ≤ mark R h τ k m - m*h/6)
    (hl : R/8 ≤ slack R k * (m*h/6)^2) (y : ℝ) :
    rebase (mark R h τ k m) (tilt h τ k m) (background s m + F) y ≤ y^2/(2*R) := by
  let x := mark R h τ k m
  have he : rebase x (tilt h τ k m) (background s m + F) y =
      rest s (long m) (m*h) y + F (y + x) := by
    rw [rest_eq s (le_refl m)]
    simp only [x, rebase, Pi.add_apply, background]
    ring
  rw [he]
  refine le_trans (add_le_add le_rfl ?_) (rest_margin s _ _ _)
  by_cases hz : F (y + x) = 0
  · rw [hz]
    exact mul_nonneg (slack_pos s).le (sq_nonneg _)
  have hu : (m:ℝ)*h/6 ≤ -y := by
    have ht : y + x ≤ x - m*h/6 := hs _ hz
    linarith only [ht]
  have hn : 0 ≤ (m:ℝ)*h/6 := div_nonneg (mul_nonneg (Nat.cast_nonneg _) s.step.le)
    (by norm_num)
  have hh := pow_le_pow_left₀ hn hu 2
  rw [neg_sq] at hh
  exact (hc _).trans (hl.trans (mul_le_mul_of_nonneg_left hh (slack_pos s).le))

end UniqueCFT.Modular.Table.Tile
end

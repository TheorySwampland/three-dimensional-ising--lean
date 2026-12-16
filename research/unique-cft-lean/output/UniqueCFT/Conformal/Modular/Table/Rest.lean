module

public import UniqueCFT.Entropy.Pulse.RailProfile
public import UniqueCFT.Geometry.Wedge.Approximation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The upper edge in the instantaneous rest frame of a pulse.
The opposite edge gives a global upper bound at the selected point.
The lower bound is in terms of the inverse horizontal displacement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table

open Geometry.Wedge Entropy.Pulse Entropy.PulseWord Set

variable {R h τ k t C : ℝ} (s : Speed R h τ k) (w : Path)

/-- Subtract the tangent line at the chosen cut. -/
def rest (t y : ℝ) : ℝ :=
  s.upperProfile w (y + s.top w t) - s.upperProfile w (s.top w t) -
    2 * y * pathBend h τ k w t

@[fun_prop] theorem continuous_rest (t : ℝ) : Continuous (rest s w t) := by
  unfold rest
  fun_prop

theorem rest_upper (t y : ℝ) : rest s w t y ≤ y ^ 2 / (2 * R) := by
  have hg := s.profile_gap w (y + s.top w t) (s.bottom w t)
  rw [s.lowerProfile_bottom, s.bottom_apply] at hg
  have he : (y + s.top w t - (t - R * pathBend h τ k w t)) ^ 2 / (2 * R) =
      y ^ 2 / (2 * R) + 2 * y * pathBend h τ k w t + 2 * R * (pathBend h τ k w t) ^ 2 := by
    have hR := s.radius
    rw [s.top_apply]
    field_simp
    ring
  rw [he] at hg
  rw [rest, s.upperProfile_top]
  linarith only [hg]

/-- A straight endpoint leaves affine tails, even in a tilted frame. -/
theorem rest_subquadratic {w : Path} (hw : Path.Straight w) (t : ℝ) :
    Subquadratic (rest s w t) := by
  intro ε he
  let a := s.top w t
  let b := 2 * pathBend h τ k w t
  let c := s.upperProfile w a
  refine ⟨max (duration h w + |a|) (max 1 ((|c| + |b|) / ε)), fun x hx => ?_⟩
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hx
  have hn : x + a ∉ Ioo 0 (duration h w) := by
    rintro ⟨hp, hq⟩
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx] at h₁
      linarith only [hq, h₁, neg_le_abs a]
    · rw [abs_of_nonpos hx] at h₁
      linarith only [hp, h₁, le_abs_self a, duration_nonneg s.step.le w]
  have hz : s.upperProfile w (x + a) = 0 := (s.profiles_support hw hn).1
  change |s.upperProfile w (x + a) - c - 2 * x * pathBend h τ k w t| ≤ _
  rw [hz, zero_sub, show 2 * x * pathBend h τ k w t = b * x by unfold b; ring]
  obtain ⟨hx₁, hx₂⟩ := max_le_iff.mp h₂
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_mul]
  have hd := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hx₂) (abs_nonneg x)
  have hc := mul_le_mul_of_nonneg_left hx₁ (abs_nonneg c)
  rw [mul_right_comm, ← sq, sq_abs] at hd
  linarith only [hd, hc, he]

theorem rest_lower_displacement (t a : ℝ) :
    -(R⁻¹ * (a - t) ^ 2) ≤ rest s w t (s.top w a - s.top w t) := by
  have he := (abs_le.mp (quadratic_error (hasDerivAt_pathDrift h τ k w)
    (fun x y => pathBend_sub_le k w x y s.step s.shoulder s.short) t a)).1
  have hs : |k| ≤ R⁻¹ := by
    rw [← one_div, le_div_iff₀' s.radius]
    exact s.subluminal.le
  rw [rest, sub_add_cancel, s.upperProfile_top, s.upperProfile_top,
    s.top_apply, s.top_apply]
  linarith only [he, mul_le_mul_of_nonneg_right hs (sq_nonneg (a - t)),
    mul_nonneg s.radius.le (sq_nonneg (pathBend h τ k w a - pathBend h τ k w t))]

theorem rest_lower (hi : ∀ a, |a - t| ≤ C * |s.top w a - s.top w t|) (y : ℝ) :
    -(R⁻¹ * C ^ 2) * (1 + y ^ 2) ≤ rest s w t y := by
  obtain ⟨a, ha⟩ := (s.top w).surjective (y + s.top w t)
  have h := hi a
  have hl := rest_lower_displacement s w t a
  rw [ha, add_sub_cancel_right] at hl h
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, sq_abs] at he
  linarith only [hl, mul_le_mul_of_nonneg_left he (inv_nonneg.mpr s.radius.le),
    mul_nonneg (inv_nonneg.mpr s.radius.le) (sq_nonneg C)]

end UniqueCFT.Modular.Table
end

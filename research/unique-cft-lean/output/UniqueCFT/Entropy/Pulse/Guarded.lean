module

public import UniqueCFT.Entropy.Pulse.RailDerivative
public import UniqueCFT.Geometry.Pulse.RailGuard
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! The true rail pair of each balanced word belongs to the guarded
class. The Lipschitz constant is allowed to grow with the physical
length, while the stationary shoulder is retained exactly. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Speed

open Geometry.Pulse PulseWord Set

variable {R h τ k : ℝ} (s : Speed R h τ k) {w : Path}

include s in
theorem bend_le (hw : Path.Straight w) (x : ℝ) :
    |pathBend h τ k w x| ≤ |k| * duration h w := by
  have hp := (mul_pos s.shoulder s.step).le
  have hn := mul_nonneg (abs_nonneg k) (duration_nonneg s.step.le w)
  rcases le_total x 0 with hx | hx
  · rwa [(before k w s.step s.shoulder s.short (hx.trans hp)).1, abs_zero]
  rcases le_total x (duration h w) with hu | hu
  · have he := pathBend_sub_of_le k w s.step s.shoulder s.short hx
    rw [(before k w s.step s.shoulder s.short hp).1, sub_zero, sub_zero] at he
    exact he.trans (mul_le_mul_of_nonneg_left hu (abs_nonneg k))
  have he := (after k w s.step s.shoulder s.short ((sub_le_self _ hp).trans hu)).1
  obtain ⟨n,he'⟩ := hw
  simpa [he, endBend, Path.coords, he', Path.horizontal] using hn

include s in
theorem profile_lipschitz (hw : Path.Straight w) {f a : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (2 * pathBend h τ k w (a x)) x) (x y : ℝ) :
    |f x - f y| ≤ 2 * (|k| * duration h w) * |x-y| := by
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := fun t => 2 * pathBend h τ k w (a t)) (C := 2 * (|k| * duration h w))
    (fun t _ => (hf t).hasDerivWithinAt)
    (fun t _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
      exact mul_le_mul_of_nonneg_left (s.bend_le hw _) zero_le_two)
    (convex_univ) (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs] using he

theorem guarded (hw : Path.Straight w) : (s.rails hw).Guarded where
  upper := ⟨_, s.profile_lipschitz hw (s.hasDerivAt_upper w)⟩
  lower := ⟨_, s.profile_lipschitz hw (s.hasDerivAt_lower w)⟩
  near := ⟨τ*h, mul_pos s.shoulder s.step, fun _ hx =>
    hx.elim (s.profiles_before w) (s.profiles_after hw)⟩

def guardedPair (hw : Path.Straight w) : Rails.GuardedPair (2*R) (duration h w) :=
  ⟨s.rails hw, s.guarded hw⟩

end UniqueCFT.Entropy.Pulse.Speed
end

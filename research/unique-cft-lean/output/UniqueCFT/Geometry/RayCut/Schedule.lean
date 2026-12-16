module

public import UniqueCFT.Geometry.RayCut.Screen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The fixed-parameter limits of a pulse schedule yield the inner
disk cover and the outer parabolic enclosure simultaneously. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RayCut

open Pulse Wedge Set Filter
open scoped Topology

/-- Positive pulse runs approaching the extreme mean speed. -/
structure Schedule (R : ℝ) where
  h : ℕ → ℝ
  τ : ℕ → ℝ
  k : ℕ → ℝ
  radius : 0 < R
  step : ∀ n, 0 < h n
  shoulder : ∀ n, 0 < τ n
  short : ∀ n, τ n < 1 / 4
  speed : ∀ n, 0 < k n
  subluminal : ∀ n, R * |k n| < 1
  small : Tendsto h atTop (𝓝 0)
  extreme : Tendsto (fun n => mean (τ n) (k n)) atTop (𝓝 R⁻¹)

namespace Schedule

variable {R : ℝ} (s : Schedule R) {A : ℕ → Set Point}

def excess (n : ℕ) := (mean (s.τ n) (s.k n))⁻¹ - R

def error (n : ℕ) := |s.k n| * s.h n ^ 2

def frame (n : ℕ) (x : ℝ) : Parameters :=
  (x, bend (s.h n) (s.τ n) (s.k n) x, drift (s.h n) (s.τ n) (s.k n) x)

theorem mean_positive (n : ℕ) : 0 < mean (s.τ n) (s.k n) :=
  mul_pos (by linarith [s.short n]) (s.speed n)

theorem speed_bound (n : ℕ) : |s.k n| ≤ R⁻¹ := by
  rw [← one_div, le_div_iff₀' s.radius]
  exact (s.subluminal n).le

theorem excess_positive (n : ℕ) : 0 < s.excess n := by
  rw [excess, sub_pos, ← one_div, lt_div_iff₀ (s.mean_positive n)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ s.radius.le) (s.subluminal n)
  rw [abs_of_pos (s.speed n)]
  exact mul_le_of_le_one_left (s.speed n).le (by linarith [s.shoulder n])

theorem excess_limit : Tendsto s.excess atTop (𝓝 0) := by
  simpa only [inv_inv, sub_self] using!
    (s.extreme.inv₀ (inv_ne_zero s.radius.ne')).sub_const R

theorem error_limit : Tendsto s.error atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    (fun n => mul_le_mul_of_nonneg_right (s.speed_bound n) (sq_nonneg _)) ?_
  simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using (s.small.pow 2).const_mul R⁻¹

theorem frame_limit_of_tendsto {x : ℝ} {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => s.frame n (u n)) atTop (𝓝 (x, x / R, x ^ 2 / R)) := by
  have hb : Tendsto (fun n => bend (s.h n) (s.τ n) (s.k n) (u n)) atTop (𝓝 (x / R)) := by
    rw [div_eq_inv_mul]
    apply (s.extreme.mul hu).congr_dist
    refine squeeze_zero (g := fun n => R⁻¹ * s.h n)
      (fun _ => dist_nonneg) (fun n => ?_) ?_
    · rw [dist_comm, Real.dist_eq]
      exact (bend_error _ _ (s.step n) (s.shoulder n).le (by linarith [s.short n])).trans
        (mul_le_mul_of_nonneg_right (s.speed_bound n) (s.step n).le)
    · simpa using s.small.const_mul R⁻¹
  have hd : Tendsto (fun n => drift (s.h n) (s.τ n) (s.k n) (u n)) atTop (𝓝 (x ^ 2 / R)) := by
    rw [div_eq_inv_mul]
    apply (s.extreme.mul (hu.pow 2)).congr_dist
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) s.error_limit
    rw [dist_comm, Real.dist_eq]
    exact drift_error _ _ (s.step n) (s.shoulder n).le (by linarith [s.short n])
  exact hu.prodMk_nhds (hb.prodMk_nhds hd)

theorem frame_limit (x : ℝ) :
    Tendsto (fun n => s.frame n x) atTop (𝓝 (x, x / R, x ^ 2 / R)) :=
  s.frame_limit_of_tendsto tendsto_const_nhds

/-- Keeping just the disks at step boundaries suffices. -/
theorem covers_steps (h : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ i : ℤ, |i * s.h n| ≤ T →
    movedDisk R (s.frame n (i * s.h n)) ⊆ A n) : Covers R A := by
  intro x
  let u (n : ℕ) := (⌊x / s.h n⌋ : ℝ) * s.h n
  have hu : Tendsto u atTop (𝓝 x) := by
    apply (tendsto_const_nhds (x := x)).congr_dist
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) s.small
    have hl := (le_div_iff₀ (s.step n)).mp (Int.floor_le (x / s.h n))
    have hr := (div_lt_iff₀ (s.step n)).mp (Int.lt_floor_add_one (x / s.h n))
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith only [hr]
  refine ⟨_, s.frame_limit_of_tendsto hu, ?_⟩
  filter_upwards [h (|x| + 1), hu.abs.eventually_le_const (lt_add_one _)] with n hn hx
  exact hn _ hx

theorem covers (h : ∀ x, ∀ᶠ n in atTop, movedDisk R (s.frame n x) ⊆ A n) :
    Covers R A :=
  fun x => ⟨_, s.frame_limit x, h x⟩

def enclosure (h : ∀ᶠ n in atTop, Screened R (s.h n) (s.τ n) (s.k n) (A n)) :
    Enclosure (2 * R) A where
  d := s.excess
  e := s.error
  vanish_d := s.excess_limit
  vanish_e := s.error_limit
  bounds := by
    filter_upwards [h] with n hn
    have hd := s.excess_positive n
    have hmean : mean (s.τ n) (s.k n) = (R + s.excess n)⁻¹ := by
      rw [excess, add_sub_cancel, inv_inv]
    exact ⟨hd, mul_nonneg (abs_nonneg _) (sq_nonneg _), _, _,
      hn.channel_subset s.radius hd (s.step n) (s.shoulder n) (s.short n)
        (s.subluminal n) hmean, fun _ => le_rfl, fun _ => le_rfl⟩

end Schedule
end UniqueCFT.Geometry.RayCut
end

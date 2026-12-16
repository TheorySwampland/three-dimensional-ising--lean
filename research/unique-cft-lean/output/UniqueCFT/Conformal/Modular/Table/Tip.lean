module

public import UniqueCFT.Entropy.Pulse.RailProfile
public import UniqueCFT.Geometry.Pulse.Adjacent
public import UniqueCFT.Geometry.Pulse.Open
public import UniqueCFT.Geometry.Pulse.RailFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each pole of the continued trajectory lies strictly outside the
light cones of the whole initial rim, except at parameter zero.
The strict margin comes from the subluminal ridge bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table

open Geometry.Pulse Geometry.Wedge Entropy.Pulse Set

variable {R h τ k a u : ℝ} (s : Speed R h τ k)

/-- The sum-of-squares identity used for either pole, with no choice
of sign for the horizontal rim coordinate. -/
private theorem pole_space {x u v w d : ℝ} (h : 0 < x ^ 2 - 2 * u * d)
    (hx : x ≠ 0) (hw : w ^ 2 = u ^ 2 - v ^ 2) :
    spacelike (u - d, x, u) (v, w, v) := by
  simp only [spacelike]
  by_cases he : u = v
  · subst v
    have hz : w = 0 := sq_eq_zero_iff.mp (hw.trans (sub_self _))
    simpa [hz] using sq_pos_of_ne_zero hx
  have hu : 0 < 2 * u * (u - v) := by
    linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr he), hw, sq_nonneg w]
  refine pos_of_mul_pos_right (a := 2 * u * (u - v)) ?_ hu.le
  have hp := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr he)) h
  have he' := congrArg (fun z => z * (2 * u * (u - v) - x ^ 2)) hw
  linarith only [hp, he', sq_nonneg (x * w - 2 * u * (u - v))]

def tip (R h τ k a u : ℝ) : Point := cap R true a (bend h τ k a) (drift h τ k a) u

theorem pole_mem (hR : 0 < R) (hu : u = R ∨ u = -R) :
    u ∈ Icc (-R) R := by
  rcases hu with rfl | rfl <;> constructor <;> linarith

theorem pole_width (hu : u = R ∨ u = -R) : width R u = 0 := by
  rcases hu with rfl | rfl <;> simp

include s

theorem tip_sign (ha : a ≠ 0) (hu : u = R ∨ u = -R) :
    0 < a * (tip R h τ k a u).2.1 := by
  have hu' : |u| = R := by rcases hu with rfl | rfl <;> simp [abs_of_pos s.radius]
  have he : |bend h τ k a * u| < |a| := by
    rw [abs_mul, hu', mul_comm]
    refine (mul_le_mul_of_nonneg_left (abs_bend_le k a s.step s.shoulder s.short)
      s.radius.le).trans_lt ?_
    rw [← mul_assoc]
    exact mul_lt_of_lt_one_left (abs_pos.mpr ha) s.subluminal
  simp only [tip, cap, pole_width hu, zero_add, orient_true]
  rcases ha.lt_or_gt with h | h
  · rw [abs_of_neg h] at he
    exact mul_pos_of_neg_of_neg h (by linarith [(abs_lt.mp he).2])
  · rw [abs_of_pos h] at he
    exact mul_pos h (by linarith [(abs_lt.mp he).1])

private theorem tip_gap (ha : a ≠ 0) (hu : u = R ∨ u = -R) :
    0 < (a + bend h τ k a * u) ^ 2 - 2 * u * (bend h τ k a ^ 2 * u + drift h τ k a) := by
  have h₀ : bend h τ k 0 = 0 := by simpa using bend_end k 0 s.step s.shoulder s.short
  have h₁ : drift h τ k 0 = 0 := by simpa using drift_end k 0 s.step s.shoulder s.short
  have hh (x y : ℝ) (hxy : x ≠ y) :
      0 < ridgeExcess R (bend h τ k) (drift h τ k) x y := by
    refine lt_of_lt_of_le ?_ (ridge_lower s.radius
      (fun t => hasDerivAt_drift k t s.step s.shoulder s.short)
      (fun x y => bend_sub_le k x y s.step s.shoulder s.short) x y)
    exact mul_pos (sub_pos.mpr s.subluminal)
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)) (by positivity))
  rcases hu with rfl | rfl
  · have hg := hh a 0 ha
    rw [ridgeExcess, h₀, h₁] at hg
    linarith only [hg]
  · have hg := hh 0 a ha.symm
    rw [ridgeExcess, h₀, h₁] at hg
    linarith only [hg]

theorem tip_rim (ha : a ≠ 0) (hu : u = R ∨ u = -R)
    (i : Bool) (v : ℝ) (hv : v ∈ Icc (-R) R) :
    spacelike (tip R h τ k a u) (rim R i v) := by
  have hs := tip_sign s ha hu
  have hx : (tip R h τ k a u).2.1 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hs
    exact lt_irrefl _ hs
  have he : (orient i (width R v)) ^ 2 = u ^ 2 - v ^ 2 := by
    have hm := pow_le_pow_left₀ (abs_nonneg v) (abs_le.mpr hv) 2
    rw [sq_abs] at hm
    have hu' : u ^ 2 = R ^ 2 := by rcases hu with rfl | rfl <;> simp
    cases i <;> simp [width, Real.sq_sqrt (sub_nonneg.mpr hm), hu']
  simp only [tip, cap, pole_width hu, zero_add, orient_true, mul_zero, sub_zero] at hx ⊢
  rw [sub_sub]
  exact pole_space (tip_gap s ha hu) hx he

end UniqueCFT.Modular.Table
end

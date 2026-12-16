module

public import UniqueCFT.Geometry.Pulse.Short.Hinge
public import UniqueCFT.Geometry.Pulse.Short.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Causal reach on the tilted half-plane

A point on or below the common edge can see a cut only near its
negative part. Both the transverse error and the intrinsic depth are
bounded by the tilt parameter times a fixed height bound.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short

open Wedge Set

variable {g : Profile} {I : Set ℝ} {p : Point} {r D w : ℝ} {z : ℂ}

private theorem reach_bound {s a b x : ℝ} (hr : 0 < r) (hd : 0 < D)
    (ha : -D < a) (hb : b ≤ 0) (hab : a ≤ b)
    (h : x^2 ≤ (s-r^2*b)*(b-a)) (hk : -s*a < x^2) : |x| < r*D := by
  have hs : s < r^2*(b-a) := by
    by_contra! hf
    have hf' := mul_nonpos_of_nonpos_of_nonneg hb (sub_nonneg.mpr hf)
    linarith only [hf', h, hk]
  have hp : s-r^2*b < r^2*D := by
    have hh := mul_lt_mul_of_pos_left (neg_lt.mp ha) (sq_pos_of_pos hr)
    linarith only [hs,hh]
  rw [← sq_lt_sq₀ (abs_nonneg _) (mul_pos hr hd).le,sq_abs,mul_pow, pow_two D,
    ← mul_assoc]
  exact h.trans_lt (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hp.le
    (by linarith only [ha,hb]) (sub_nonneg.mpr hab) (by positivity))

theorem reach {hr : 0 < r} (hd : 0 < D) (hb : ∀ x, -D < g x)
    (hi : ∀ x, g x < 0 → ∀ y, |x-y| < r*D → y ∈ I)
    (hp : p ∈ region g) (hz : z.im ≤ 0) (hn : ¬spacelike p (tilt hr 0 (plane z))) :
    z.re ∈ I ∧ -(r*D) < z.im := by
  let b := z.im/r
  have hb' : b ≤ 0 := div_nonpos_of_nonpos_of_nonneg hz hr.le
  have hu := pos_of_mem hp
  have hv : g p.2.1 < p.2.2 := by simpa [cover] using lt_cover hp p.2.1
  have hh : 0 < p.1-r^2*b :=
    sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) hb').trans_lt hu)
  have he : (p.2.1-z.re)^2 ≤ (p.1-r^2*b)*(b-p.2.2) := by
    simp only [spacelike,not_lt,tilt_apply,plane,add_zero] at hn
    have hb : r^2*b = r*z.im := by unfold b; field_simp
    rw [hb]
    unfold b
    linarith only [hn]
  have hv' : p.2.2 ≤ b := by
    by_contra! hf
    exact (not_lt_of_ge (sq_nonneg _)) (he.trans_lt
      (mul_neg_of_pos_of_neg hh (sub_neg.mpr hf)))
  have hl := (hb p.2.1).trans hv
  refine ⟨?_,?_⟩
  · by_cases h : g z.re < 0
    · exact hi z.re h z.re (by rw [sub_self,abs_zero]; exact mul_pos hr hd)
    have hw := lt_cover hp z.re
    rw [cover,← sub_lt_iff_lt_add',lt_div_iff₀ hu] at hw
    exact hi _ (hv.trans_le (hv'.trans hb')) _
      (reach_bound hr hd hl hb' hv' he (by
        linarith only [hw,mul_nonneg (le_of_not_gt h) hu.le]))
  · have ht := hl.trans_le hv'
    rw [show -(r*D) = -D*r by ring]
    exact (lt_div_iff₀ hr).mp ht

end UniqueCFT.Geometry.Pulse.Short
end

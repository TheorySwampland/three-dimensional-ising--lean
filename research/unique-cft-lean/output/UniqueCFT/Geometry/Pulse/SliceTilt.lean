module

public import UniqueCFT.Geometry.Pulse.SliceUnion
public import UniqueCFT.Geometry.Pulse.Tilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common strict graph can meet a plane tangentially along a flat
edge. Away from that plane a fixed positive separation suffices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Slice

open Wedge Set

variable {r c δ : ℝ} {A B : Set Point}

def TimeBound (A : Set Point) : Prop := ∃ C : ℝ, ∀ p ∈ A, |time p| ≤ C

theorem TimeBound.union (ha : TimeBound A) (hb : TimeBound B) : TimeBound (A ∪ B) := by
  obtain ⟨C,hC⟩ := ha
  obtain ⟨D,hD⟩ := hb
  refine ⟨max C D,fun p hp => ?_⟩
  exact hp.elim (fun h => (hC p h).trans (le_max_left _ _))
    (fun h => (hD p h).trans (le_max_right _ _))

theorem TimeBound.plane_image (U : Set ℂ) : TimeBound (plane '' U) := by
  refine ⟨0,?_⟩
  rintro _ ⟨z,_,rfl⟩
  simp

theorem plane_bound (hr : 0 < r) (hr' : r < 1) (c : ℝ) (x y : ℂ) :
    (time (tilt hr c (plane x)) - time (tilt hr c (plane y)))^2 ≤
      (1/r^2) * square (tilt hr c (plane x)) (tilt hr c (plane y)) := by
  have he : r * (time (tilt hr c (plane x)) - time (tilt hr c (plane y))) =
      (1-r^2)*(x.im-y.im)/2 := by
    simp only [time,tilt_apply,plane]
    field_simp
    ring
  have hs : square (tilt hr c (plane x)) (tilt hr c (plane y)) =
      (x.im-y.im)^2 + (x.re-y.re)^2 := by
    simp only [square,tilt_apply,plane,add_sub_add_right_eq_sub,← sub_div,← mul_sub]
    field_simp
  have h₀ : 0 ≤ 1-r^2 := sub_nonneg.mpr
    (by simpa using pow_le_pow_left₀ hr.le hr'.le 2)
  have h₁ := pow_le_pow_left₀ h₀ (show 1-r^2 ≤ 1 by linarith only [sq_nonneg r]) 2
  rw [hs,div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hr), mul_comm _ (r^2),
    ← mul_pow, he,div_pow,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (x.im-y.im)),
    sq_nonneg (x.im-y.im),sq_nonneg (x.re-y.re)]

theorem tilted_bound (hr : 0 < r) (hr' : r < 1) (c : ℝ) (U : Set ℂ) :
    Bound (tilt hr c '' (plane '' U)) (tilt hr c '' (plane '' U)) := by
  refine ⟨1/r^2,by positivity,?_⟩
  rintro _ ⟨_,⟨x,_,rfl⟩,rfl⟩ _ ⟨_,⟨y,_,rfl⟩,rfl⟩
  exact plane_bound hr hr' c x y

theorem bound_of_margin {K : ℝ} (hk : 0 < K) (ha : TimeBound A) (hb : TimeBound B)
    (hd : 0 < δ) (hs : ∀ p ∈ A, ∀ q ∈ B,
      δ ≤ square p q ∨ (time p - time q)^2 ≤ K * square p q) : Bound A B := by
  obtain ⟨C,hC⟩ := ha
  obtain ⟨D,hD⟩ := hb
  let L := (C+D)^2/δ
  refine ⟨max K L,hk.trans_le (le_max_left _ _),fun p hp q hq => ?_⟩
  rcases hs p hp q hq with h | h
  · have hh := pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hC p hp) (hD q hq))) 2
    rw [sq_abs] at hh
    have he : L * δ = (C+D)^2 := div_mul_cancel₀ _ hd.ne'
    exact hh.trans (he.symm.trans_le (mul_le_mul (le_max_right _ _) h hd.le
      (hk.le.trans (le_max_left _ _))))
  · exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h) hk))

end UniqueCFT.Geometry.Pulse.Slice
end

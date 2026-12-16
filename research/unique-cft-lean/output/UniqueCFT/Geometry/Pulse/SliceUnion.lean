module

public import UniqueCFT.Geometry.Pulse.Slice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Combining pieces of strict graphs. A bound in terms of the
Minkowski square is stable under taking a finite maximum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Slice

open Wedge Set

def square (p q : Point) : ℝ :=
  (p.1 - q.1) * (p.2.2 - q.2.2) + (p.2.1 - q.2.1)^2

theorem square_comm (p q : Point) : square p q = square q p := by
  unfold square
  ring

theorem square_eq (p q : Point) :
    square p q = dist (position p) (position q)^2 - (time p - time q)^2 := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, position, time, square]
  ring

/-- A single uniform strict speed across the indicated pair of sets. -/
def Bound (U V : Set Point) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ p ∈ U, ∀ q ∈ V, (time p - time q)^2 ≤ K * square p q

variable {U V W : Set Point}

theorem Bound.symm (h : Bound U V) : Bound V U := by
  obtain ⟨K,hK,h⟩ := h
  refine ⟨K,hK,fun p hp q hq => ?_⟩
  rw [square_comm, sub_sq_comm]
  exact h q hq p hp

theorem Bound.mono (h : Bound U V) {A B : Set Point} (ha : A ⊆ U) (hb : B ⊆ V) :
    Bound A B := by
  obtain ⟨K,hK,h⟩ := h
  exact ⟨K,hK,fun p hp q hq => h p (ha hp) q (hb hq)⟩

theorem Bound.union_left (h : Bound U W) (h' : Bound V W) : Bound (U ∪ V) W := by
  obtain ⟨K,hK,h⟩ := h
  obtain ⟨L,hL,h'⟩ := h'
  refine ⟨max K L,hK.trans_le (le_max_left _ _),?_⟩
  rintro p (hp | hp) q hq
  · have he := h p hp q hq
    have hs := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans he) hK
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs)
  · have he := h' p hp q hq
    have hs := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans he) hL
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs)

theorem Bound.union_right (h : Bound W U) (h' : Bound W V) : Bound W (U ∪ V) :=
  (h.symm.union_left h'.symm).symm

theorem Bound.union (h : Bound U U) (h' : Bound V V) (hc : Bound U V) :
    Bound (U ∪ V) (U ∪ V) :=
  (h.union_right hc).union_left (hc.symm.union_right h')

theorem Bound.slice (h : Bound U U) : ∃ f : Slice, U ⊆ f.graph := by
  obtain ⟨_,hk,he⟩ := h
  exact minkowski hk.le he

theorem bound (f : Slice) : Bound f.graph f.graph := by
  let c := (f.speed : ℝ)
  have hc : 0 ≤ c := f.speed.coe_nonneg
  have hc' : c < 1 := f.strict
  have hd : 0 < 1 - c^2 := sub_pos.mpr (by simpa using pow_lt_pow_left₀ hc' hc (by decide : 2 ≠ 0))
  refine ⟨1 / (1-c^2),one_div_pos.mpr hd,fun p hp q hq => ?_⟩
  have hl := f.lip.dist_le_mul (position p) (position q)
  rw [show f.height (position p) = time p from hp,
    show f.height (position q) = time q from hq, Real.dist_eq] at hl
  have he := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs, mul_pow] at he
  change (time p - time q)^2 ≤ c^2 * dist (position p) (position q)^2 at he
  rw [square_eq, div_mul_eq_mul_div, le_div_iff₀ hd]
  have hh : (time p - time q)^2 ≤ dist (position p) (position q)^2 :=
    he.trans (mul_le_of_le_one_left (sq_nonneg _) (by linarith only [hd]))
  linarith only [he,mul_le_mul_of_nonneg_left hh hd.le]

theorem bound_plane (A : Set ℂ) : Bound (plane '' A) (plane '' A) := by
  refine ⟨1,one_pos,?_⟩
  rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩
  simp only [square_eq, time_plane, sub_self, zero_pow (by decide : 2 ≠ 0), sub_zero, one_mul]
  exact sq_nonneg _

end UniqueCFT.Geometry.Pulse.Slice
end

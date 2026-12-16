module

public import UniqueCFT.Geometry.Pulse.Arm
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Separation by the common disk rim. The transverse projection of
a segment crosses a semicircle between an inside and an outside point.
Spacelike separation of both endpoints from that single rim point
suffices. No differentiability of the moving frame is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set

variable {R L T : ℝ} {right : Bool} {p y : Point} {b c d e : ℝ → ℝ}

private theorem spacelike_of_crossing {t q : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hp : spacelike p (q, (1-t)*p.2.1 + t*y.2.1, (1-t)*p.2.2 + t*y.2.2))
    (hy : spacelike y (q, (1-t)*p.2.1 + t*y.2.1, (1-t)*p.2.2 + t*y.2.2)) :
    spacelike p y := by
  have ht' := sub_pos.mpr ht.2
  have h := add_pos (mul_pos ht' hp) (mul_pos ht.1 hy)
  refine pos_of_mul_pos_right (a := t*(1-t)) ?_ (mul_pos ht.1 ht').le
  dsimp only at h
  exact h.trans_eq (by ring)

/-- A separating rim in projection may be used without choosing a
common spacelike graph for the two regions. -/
theorem outside.separate (hp : outside R right p) (hu : y.2.2 ∈ Icc (-R) R)
    (hx : orient right y.2.1 < width R y.2.2)
    (hy : ∀ u ∈ Icc (-R) R, spacelike y (rim R right u)) : spacelike p y := by
  let X := fun t : ℝ => (1-t)*p.2.1 + t*y.2.1
  let U := fun t : ℝ => (1-t)*p.2.2 + t*y.2.2
  let F := fun t : ℝ => orient right (X t) - width R (U t)
  have hf : Continuous F := by unfold F X U; fun_prop
  have h₀ : 0 < F 0 := by simpa [F, X, U] using sub_pos.mpr hp.2.1
  have h₁ : F 1 < 0 := by simpa [F, X, U] using sub_neg.mpr hx
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo' zero_le_one hf.continuousOn
    (show 0 ∈ Ioo (F 1) (F 0) from ⟨h₁,h₀⟩)
  have hu' : U t ∈ Icc (-R) R :=
    convex_Icc (𝕜 := ℝ) (-R) R (abs_le.mp hp.1.le)
      hu (sub_nonneg.mpr ht.2.le) ht.1.le
        (sub_add_cancel 1 t)
  have he' : rim R right (U t) = (U t, X t, U t) := by
    have ht' : orient right (X t) = width R (U t) := sub_eq_zero.mp he
    rw [rim, ← ht', orient_twice]
  have hl := hp.2.2 _ hu'
  have hr := hy _ hu'
  rw [he'] at hl hr
  exact spacelike_of_crossing ht hl hr

theorem spacelike_disk (hp : p ∈ arm R L right b c) (hy : y ∈ disk R) :
    spacelike p y := by
  have h : outside R right p := (show p ∈ rawArm R L right b c from interior_subset hp).1
  obtain ⟨hu,hx,hm⟩ := interior_subset hy
  refine h.separate (abs_le.mp hu.le) ?_ (hm right)
  exact lt_of_le_of_lt (by cases right; exact neg_le_abs _; exact le_abs_self _) hx

theorem outside.far_rim (g : outside R false y) {u : ℝ} (hu : u ∈ Icc (-R) R) :
    spacelike y (rim R true u) := by
  rcases (Real.sqrt_nonneg (R^2 - u^2)).eq_or_lt with hz | hz
  · have he : rim R true u = rim R false u := by simp [rim, width, ← hz]
    exact he.symm ▸ g.2.2 u hu
  · have hw : 0 < width R u := hz
    refine g.separate hu (neg_lt_self hw) ?_
    intro v _
    have hv : 0 ≤ width R v := Real.sqrt_nonneg _
    have hd : 0 < width R u - -width R v := by linarith
    exact add_pos_of_nonneg_of_pos (mul_self_nonneg (u-v)) (sq_pos_of_pos hd)

theorem spacelike_arms (hp : p ∈ arm R L true b c) (hy : y ∈ arm R T false d e) :
    spacelike p y := by
  have h : outside R true p := (show p ∈ rawArm R L true b c from interior_subset hp).1
  have g : outside R false y := (show y ∈ rawArm R T false d e from interior_subset hy).1
  refine h.separate (abs_le.mp g.1.le) ?_ (fun _ hu => g.far_rim hu)
  have hn : 0 ≤ width R y.2.2 := Real.sqrt_nonneg _
  simpa using (neg_lt_neg g.2.1).trans_le ((neg_nonpos.mpr hn).trans hn)

end UniqueCFT.Geometry.Pulse
end

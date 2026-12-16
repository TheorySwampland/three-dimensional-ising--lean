module

public import UniqueCFT.Geometry.Pulse.Adjacent
import Mathlib.Tactic.Ring

/-! A semicircle separates the two open sides even when one of the
test points is exactly on an extreme null slice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RayCut

open Pulse Wedge Set

variable {R : ℝ} {i : Bool} {p y : Point}

/-- A version of rim separation allowing both poles in the projection. -/
theorem rim_separates (hu : p.2.2 ∈ Icc (-R) R) (hv : y.2.2 ∈ Icc (-R) R)
    (hx : width R p.2.2 < orient i p.2.1) (hy : orient i y.2.1 < width R y.2.2)
    (hp : ∀ u ∈ Icc (-R) R, spacelike p (rim R i u))
    (hq : ∀ u ∈ Icc (-R) R, spacelike y (rim R i u)) : spacelike p y := by
  let X := fun t : ℝ => (1-t)*p.2.1 + t*y.2.1
  let U := fun t : ℝ => (1-t)*p.2.2 + t*y.2.2
  let F := fun t : ℝ => width R (U t) - orient i (X t)
  have hc : Continuous F := by unfold F U X; fun_prop
  have h₀ : F 0 < 0 := by simpa [F, U, X] using sub_neg.mpr hx
  have h₁ : 0 < F 1 := by simpa [F, U, X] using sub_pos.mpr hy
  obtain ⟨t,ht,hz⟩ := intermediate_value_Ioo zero_le_one hc.continuousOn
    (show 0 ∈ Ioo (F 0) (F 1) from ⟨h₀,h₁⟩)
  have ht' := sub_pos.mpr ht.2
  have he : U t ∈ Icc (-R) R := convex_Icc (𝕜 := ℝ) (-R) R hu hv ht'.le ht.1.le
    (sub_add_cancel 1 t)
  have hr : rim R i (U t) = (U t, X t, U t) := by
    have hw : width R (U t) = orient i (X t) := sub_eq_zero.mp hz
    rw [rim, hw, orient_twice]
  have h := add_pos (mul_pos ht' (hp _ he)) (mul_pos ht.1 (hq _ he))
  rw [hr] at h
  refine pos_of_mul_pos_right (a := t*(1-t)) ?_ (mul_pos ht.1 ht').le
  simp only [U, X] at h
  exact h.trans_eq (by ring)

end UniqueCFT.Geometry.RayCut
end

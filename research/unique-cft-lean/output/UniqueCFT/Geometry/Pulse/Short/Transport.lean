module

public import UniqueCFT.Geometry.Pulse.Short.Platform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact transport of both sides of a null cut under a moving frame. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short.Platform

open Wedge Set

variable {a L C ρ s x : ℝ} {i : Rails a L} (p : Platform i C ρ s x)

private def clearance (q r : Point) :=
  (q.1 - r.1)*(q.2.2 - r.2.2) + (q.2.1 - r.2.1)^2

private theorem boost_clearance {t : ℝ} (ht : 0 < t) (q r : Point) :
    clearance (boost t q) (boost t r) = clearance q r := by
  simp only [clearance,boost]
  rw [← sub_div,← mul_sub,← mul_assoc,div_mul_cancel₀ _ ht.ne']

private theorem preserved (q r : Point) : clearance (p.F q) (p.F r) = clearance q r := by
  rw [F_apply,F_apply,boost_clearance (div_pos p.room.width p.room.height)]
  simp only [clearance,nullMove]
  ring

theorem spacelike_iff (q r : Point) : spacelike (p.F q) (p.F r) ↔ spacelike q r := by
  change 0 < clearance _ _ ↔ 0 < clearance _ _
  rw [p.preserved]

private def wall (f : Profile) (q : Point) := ∀ y, 0 ≤ clearance q (0,y,f y)

private theorem forward (f : Profile) (q : Point) :
    q ∈ raw f ↔ 0 < q.1 ∧ wall f q := by
  refine and_congr_right fun hq => forall_congr' fun y => ?_
  change f y ≤ q.2.2 + (q.2.1-y)^2 / q.1 ↔ 0 ≤ (q.1 - 0) * (q.2.2-f y) + (q.2.1-y)^2
  rw [sub_zero,← sub_le_iff_le_add',le_div_iff₀ hq]
  constructor <;> intro he <;> linarith only [he]

private theorem backward (f : Profile) (q : Point) :
    reflect q ∈ raw (-f) ↔ q.1 < 0 ∧ wall f q := by
  rw [forward]
  simp only [reflect,neg_pos,wall,clearance,Pi.neg_apply,sub_zero]
  refine and_congr_right fun _ => forall_congr' fun y => ?_
  constructor <;> intro he <;> linarith only [he]

theorem edge (f : Profile) (y : ℝ) :
    p.F (0,y+x,(p.roof+f) (y+x)) = (0,y,(p.h+p.move f) y) := by
  simp only [F_apply,nullMove,boost,zero_div,Pi.add_apply,h,move,offset]
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> dsimp <;> ring

private theorem cut (f : Profile) (q : Point) :
    wall (p.roof+f) q ↔ wall (p.h+p.move f) (p.F q) := by
  have e (y : ℝ) : clearance (p.F q) (0,y,(p.h+p.move f) y) =
      clearance q (0,y+x,(p.roof+f) (y+x)) := by
    rw [← p.edge,p.preserved]
  constructor
  · intro hw y
    rw [e]
    exact hw _
  · intro hw y
    have h := hw (y-x)
    rw [e,sub_add_cancel] at h
    exact h

private theorem interior_image (e : Point ≃ₜ Point) {U V : Set Point}
    (he : ∀ q, q ∈ U ↔ e q ∈ V) : e '' interior U = interior V := by
  rw [show U = e ⁻¹' V by exact Set.ext he,← e.preimage_interior,
    e.surjective.image_preimage]

theorem region_image (f : Profile) :
    p.F '' region (p.roof+f) = region (p.h+p.move f) := by
  apply interior_image
  intro q
  rw [forward,forward,p.cut]
  exact and_congr_left fun _ => (div_pos_iff_of_pos_right
    (div_pos p.room.width p.room.height)).symm

private theorem reverse (f : Profile) : opposite f = interior (reflect ⁻¹' raw (-f)) := by
  let e : Point ≃ₜ Point :=
    { toFun := reflect
      invFun := reflect
      left_inv := by intro p; simp [reflect]
      right_inv := by intro p; simp [reflect]
      continuous_toFun := continuous_reflect
      continuous_invFun := continuous_reflect }
  exact e.preimage_interior _

theorem opposite_image (f : Profile) :
    p.F '' opposite (p.roof+f) = opposite (p.h+p.move f) := by
  rw [reverse,reverse]
  apply interior_image
  intro q
  rw [mem_preimage,mem_preimage,backward,backward,p.cut]
  apply and_congr_left
  intro _
  change q.1 < 0 ↔ q.1/(ρ/s) < 0
  rw [div_lt_iff₀ (div_pos p.room.width p.room.height),zero_mul]

theorem opposite_roof : p.F '' opposite p.roof = opposite p.h := by
  simpa only [add_zero,show p.move 0 = 0 by funext y; simp [move]] using p.opposite_image 0

theorem region_roof : p.F '' region p.roof = region p.h := by
  simpa only [add_zero,show p.move 0 = 0 by funext y; simp [move]] using p.region_image 0

end UniqueCFT.Geometry.Pulse.Short.Platform
end

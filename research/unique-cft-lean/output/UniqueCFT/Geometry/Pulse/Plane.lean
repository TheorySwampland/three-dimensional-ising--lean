module

public import UniqueCFT.Geometry.Pulse.Open
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
The equal-time section of the central disk and either straight arm.
At equal time spacelike separation reduces to distinct Euclidean
positions. The strict inequalities remove the entire shared semicircle.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Set Filter
open scoped Topology

open Wedge

/-- Complex position with horizontal coordinate `re` and vertical coordinate
`im`, written in the two null coordinates at time zero. -/
def plane (z : ℂ) : Point := (z.im, z.re, z.im)

@[fun_prop] theorem continuous_plane : Continuous plane := by unfold plane; fun_prop

theorem plane_eq (z : ℂ) : plane z = ofSpaceTime 0 z.im z.re := by
  simp [plane, ofSpaceTime]

theorem plane_injective : Function.Injective plane :=
  fun _ _ he => Complex.ext (congrArg (fun p : Point => p.2.1) he) (congrArg Prod.fst he)

theorem plane_spacelike_iff (z : ℂ) (x u : ℝ) :
    spacelike (plane z) (u, x, u) ↔ z.im ≠ u ∨ z.re ≠ x := by
  by_cases h : z.im = u
  · simp [spacelike, plane, h, sq_pos_iff, sub_ne_zero]
  · rw [iff_true_intro (Or.inl h : z.im ≠ u ∨ z.re ≠ x), iff_true]
    exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr (sub_ne_zero.mpr h)) (sq_nonneg _)

theorem spacelike_plane (z w : ℂ) : spacelike (plane z) (plane w) ↔ z ≠ w := by
  rw [show plane w = (w.im, w.re, w.im) from rfl, plane_spacelike_iff]
  exact ⟨fun h he => by subst w; simp at h, fun h =>
    or_iff_not_imp_left.mpr fun him hre => h (Complex.ext hre (not_not.mp him))⟩

variable {R L : ℝ} {right : Bool} {z : ℂ}

theorem plane_mem_disk :
    plane z ∈ disk R ↔ |z.im| < R ∧ |z.re| < width R z.im := by
  rw [mem_disk_iff]
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
  intro right u _
  rw [rim, plane_spacelike_iff]
  by_cases he : z.im = u
  · right
    rw [← he]
    cases right <;> simp only [orient_false, orient_true] <;> intro ht <;>
      linarith only [ht, (abs_lt.mp h.2).1, (abs_lt.mp h.2).2]
  exact Or.inl he

theorem plane_outside :
    outside R right (plane z) ↔ |z.im| < R ∧ width R z.im < orient right z.re := by
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
  intro u _
  rw [rim, plane_spacelike_iff]
  by_cases he : z.im = u
  · right
    intro hx
    have hm := h.2
    rw [he, hx, orient_twice] at hm
    exact lt_irrefl _ hm
  exact Or.inl he

theorem plane_mem_arm :
    plane z ∈ arm R L right 0 0 ↔
      |z.im| < R ∧ width R z.im < orient right z.re ∧ orient right z.re < width R z.im + L := by
  rw [arm_eq_rawArm R L right continuous_zero continuous_zero]
  simp only [rawArm, mem_ofPred_eq, plane_outside, Pi.zero_apply, zero_mul, add_zero,
    show (plane z).2.1 = z.re from rfl, show (plane z).2.2 = z.im from rfl]
  refine ⟨fun h => ⟨h.1.1, h.1.2, h.2.1⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2, ?_⟩⟩
  intro q hq
  simp only [cap, mul_zero, zero_mul, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero,
    plane_spacelike_iff]
  rcases hq with he | he
  · by_cases hi : z.im = q.1
    · right
      rw [show q.2 = 1 from he.2, one_mul, ← hi]
      intro hq'
      have hx := h.2.2
      rw [hq', orient_twice] at hx
      exact lt_irrefl _ hx
    · exact Or.inl hi
  · left
    intro hi
    rcases he.1 with hlo | hhi
    · exact (abs_lt.mp h.1).1.ne' (hi.trans hlo)
    · exact (abs_lt.mp h.1).2.ne (hi.trans hhi)


end UniqueCFT.Geometry.Pulse
end

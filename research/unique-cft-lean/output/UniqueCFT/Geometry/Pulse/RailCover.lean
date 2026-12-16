module

public import UniqueCFT.Geometry.Pulse.Rails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Pass strict spacelike tests on the horizontal plane to its open causal
development. Translation of a cut is allowed in the first null coordinate.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Set Filter
open scoped Topology

open Wedge Metric

variable {a L : ℝ} {p q : Point}


/-- The other null projection to time zero reads the first coordinate. -/
def otherFoot (p : Point) : ℂ := ⟨p.2.1, p.1⟩

theorem otherFoot_mem (p : Point) : otherFoot p ∈ shadow p := by
  rw [mem_shadow]
  simp [otherFoot, spacelike, plane]

variable {U : Set ℂ}

theorem spacelike_of_shadow (hp : p ∈ develop U)
    (h : ∀ z ∈ U, spacelike (plane z) q) : spacelike p q := by
  have hd : Disjoint U (shadow q) :=
    disjoint_left.mpr fun z hz hq => (mem_shadow.mp hq) (space_symm (h z hz))
  exact spacelike_develop hd hp (show q ∈ develop (shadow q) from Subset.rfl)

theorem develop_above {f : ℝ → ℝ} (ho : IsOpen U)
    (hu : ∀ z ∈ U, a < z.im)
    (hs : ∀ z ∈ U, ∀ x, spacelike (plane z) (a,x,f x)) :
    develop U ⊆ shiftRail a ⁻¹' region f := by
  have e : shiftRail a ⁻¹' region f = interior (shiftRail a ⁻¹' raw f) := by
    let g : Point ≃ₜ Point :=
      { toFun := shiftRail a
        invFun := shiftRail (-a)
        left_inv := by intro p; simp [shiftRail]
        right_inv := by intro p; simp [shiftRail]
        continuous_toFun := continuous_shiftRail _
        continuous_invFun := continuous_shiftRail _ }
    exact g.preimage_interior _
  rw [e]
  refine interior_maximal ?_ (isOpen_develop ho)
  intro p hp
  have hq : 0 < p.1 - a := sub_pos.mpr (hu _ (hp (otherFoot_mem p)))
  refine ⟨hq, ?_⟩
  intro x
  have h := spacelike_of_shadow hp (q := (a,x,f x)) (fun z hz => hs z hz x)
  change f x ≤ p.2.2 + (p.2.1 - x) ^ 2 / (p.1 - a)
  rw [← sub_le_iff_le_add', le_div_iff₀ hq]
  simp only [spacelike] at h
  linarith only [h]

theorem develop_below {f : ℝ → ℝ} (ho : IsOpen U)
    (hu : ∀ z ∈ U, z.im < a)
    (hs : ∀ z ∈ U, ∀ x, spacelike (plane z) (a,x,f x)) :
    develop U ⊆ shiftRail a ⁻¹' opposite f := by
  have e : shiftRail a ⁻¹' opposite f = interior ((reflect ∘ shiftRail a) ⁻¹' raw (-f)) := by
    let g : Point ≃ₜ Point :=
      { toFun := reflect ∘ shiftRail a
        invFun := shiftRail (-a) ∘ reflect
        left_inv := by intro p; simp [shiftRail, reflect]
        right_inv := by intro p; simp [shiftRail, reflect]
        continuous_toFun := continuous_reflect.comp (continuous_shiftRail _)
        continuous_invFun := (continuous_shiftRail _).comp continuous_reflect }
    exact g.preimage_interior _
  rw [e]
  refine interior_maximal ?_ (isOpen_develop ho)
  intro p hp
  have hq : 0 < -(p.1 - a) := neg_pos.mpr (sub_neg.mpr (hu _ (hp (otherFoot_mem p))))
  refine ⟨hq, ?_⟩
  intro x
  have h := spacelike_of_shadow hp (q := (a,x,f x)) (fun z hz => hs z hz x)
  change -f x ≤ -p.2.2 + (p.2.1 - x) ^ 2 / -(p.1 - a)
  rw [← sub_le_iff_le_add', le_div_iff₀ hq]
  simp only [spacelike] at h
  linarith only [h]


end UniqueCFT.Geometry.Pulse
end

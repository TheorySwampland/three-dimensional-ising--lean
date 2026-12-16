module

public import UniqueCFT.Observation.Collision.Distance

/-!
# Enlarged integration boxes for the remaining labels

The small excluded ball is retained when enlarging each domain. Its
center and radius are fixed before any of the remaining coordinates
are integrated.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Collision

open MeasureTheory

variable {X : Type*} [PseudoMetricSpace X] {n m N : ℕ}

namespace Branch

/-- Slot of the first removed position, present in every branch. -/
def anchor (b : Branch N) : Fin b.removed := ⟨0, b.removed_pos⟩

@[simp] theorem fixed_anchor (b : Branch N) (l : Fin 4 → Fin n) :
    b.fixed l b.anchor = l 0 := by cases b <;> rfl

end Branch

namespace Geometry

variable (g : Geometry)

/-- Full window outside the hole, or a smaller annulus for a witness. -/
def box (b : Branch N) (z : X) (near : Prop) : Set X :=
  {u | g.hole b ≤ dist z u ∧ (near → dist z u ≤ g.enlargement * g.s.nearWidth b)}

variable [MeasurableSpace X] {l : Fin 4 → Fin n} {b : Branch N}

theorem measurable_box [BorelSpace X] [SecondCountableTopology X]
    (b : Branch N) (z : X) (near : Prop) : MeasurableSet (g.box b z near) := by
  rw [box, Set.ofPred_and]
  exact MeasurableSet.inter (measurableSet_le measurable_const (by fun_prop))
    (MeasurableSet.imp (MeasurableSet.const near) (measurableSet_le (by fun_prop) measurable_const))

theorem mem_boxes (o : b.Ordering l m) {y : Fin b.removed → X} {x : Fin m → X}
    (h : g.legal (assemble o.e y x) (l 0) (l 1) (l 2) (l 3) b) :
    x ∈ Set.univ.pi (fun i => g.box b (y b.anchor) (i ∈ o.near)) := by
  have he : assemble o.e y x (l 0) = y b.anchor := by
    have := congrFun (o.fixed_assemble y x) b.anchor
    simpa only [Function.comp_apply, Branch.fixed_anchor] using this
  intro i _
  constructor
  · simpa only [he, assemble_right] using g.remaining_dist h (o.right_ne_fixed i)
  · intro hi
    simpa only [he, assemble_right] using g.witness_dist h ((o.mem_near i).mp hi)

variable {B Ω : Type*} [MeasurableSpace B]
    [MeasurableSpace Ω]

/-- The local experiments required by a finite dyadic cutoff. Every
box is either a subset of the original domain or a ball of radius
bounded by the enlargement factor times its assigned width. -/
def Windows (ρ : Measure B) (p : B → Ω → ℝ) (ξ : Ω → X → ℝ) (μ : Measure X)
    (c K : ℝ) (N : ℕ) : Prop :=
  ∀ (b : Branch N) (z : X) (near : Prop) [Decidable near],
    Window ρ p ξ g.s.γ c K (μ.restrict (g.box b z near))
      (if near then g.s.nearWidth b else g.s.l)

theorem windows_of_subsets [BorelSpace X] [SecondCountableTopology X]
    {ρ : Measure B} {p : B → Ω → ℝ} {ξ : Ω → X → ℝ} {μ : Measure X} {c K : ℝ}
    (hfull : ∀ S : Set X, MeasurableSet S →
      Window ρ p ξ g.s.γ c K (μ.restrict S) g.s.l)
    (hball : ∀ (i : Fin N) (z : X) (S : Set X), MeasurableSet S →
      S ⊆ Metric.closedBall z (g.enlargement * g.s.width i) →
      Window ρ p ξ g.s.γ c K (μ.restrict S) (g.s.width i)) :
    g.Windows ρ p ξ μ c K N := by
  intro b z near hdec
  have hm := g.measurable_box b z near
  split
  next h =>
    have hs : g.box b z near ⊆ Metric.closedBall z (g.enlargement * g.s.nearWidth b) := by
      intro x hx
      rw [Metric.mem_closedBall, dist_comm]
      exact hx.2 h
    cases b <;> first | exact hfull _ hm | exact hball _ z _ hm hs
  next => exact hfull _ hm

end Geometry
end UniqueCFT.Observation.Collision
end

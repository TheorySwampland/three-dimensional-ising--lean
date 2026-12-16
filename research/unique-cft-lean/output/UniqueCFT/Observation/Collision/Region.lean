module

public import UniqueCFT.Observation.Collision.Ordering
public import UniqueCFT.Observation.Collision.Volume

/-! The outer integration region for each branch of the collision cover. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Collision

open MeasureTheory

variable {X : Type*} [PseudoMetricSpace X] {N n m : ℕ}

namespace Regime

/-- A domain for the positions fixed before conditioning. -/
def region (s : Regime) : (b : Branch N) → Set (Fin b.removed → X)
  | .single | .crowdedSingle _ => Set.univ
  | .cancellation i | .pair i | .crowdedPair i _ => pairRegion (s.width i)
  | .triple i j | .crowdedTriple i j _ => tripleRegion (s.width i) (s.width j)

variable [MeasurableSpace X] [SecondCountableTopology X] [BorelSpace X]

theorem measurable_region (s : Regime) (b : Branch N) :
    MeasurableSet (s.region (X := X) b) := by
  cases b <;> first
    | exact MeasurableSet.univ
    | exact measurable_pairRegion _
    | exact measurable_tripleRegion _ _

theorem volume_region {s : Regime} {μ : Measure X} [IsFiniteMeasure μ] {Q : ℝ}
    (hv : VolumeBound s μ Q) (b : Branch N) :
    (locations μ b.removed).real (s.region b) ≤ (Q ^ 3 * s.volumeFactor b) ^ 2 := by
  cases b <;> first
    | exact hv.single
    | exact hv.pair (s.width_pos _)
    | exact hv.triple (s.width_pos _) (s.width_pos _)

end Regime

namespace Geometry

variable {g : Geometry} {l : Fin 4 → Fin n} {b : Branch N}

/-- The fixed coordinates always satisfy the two volume restrictions. -/
theorem mem_region {x : Fin n → X}
    (h : g.legal x (l 0) (l 1) (l 2) (l 3) b) : x ∘ b.fixed l ∈ g.s.region b := by
  cases b with
  | single | crowdedSingle => exact Set.mem_univ _
  | cancellation => exact h.2.2
  | pair => exact h.2.2.2
  | crowdedPair => exact h.2.2.2.1.2
  | triple => exact ⟨h.2.2.1.2, h.2.2.2.2⟩
  | crowdedTriple => exact ⟨h.2.2.2.2.1.2, h.2.2.2.2.2.1.2⟩

end Geometry

namespace Terms

variable {B : Type*} [MeasurableSpace X] (T : Terms B X n) (g : Geometry) (ε : ℝ)
    {l : Fin 4 → Fin n} {b : Branch N}

omit [MeasurableSpace X] in
theorem contribution_of_illegal (z : B × (Fin n → X))
    (h : ¬g.legal z.2 (l 0) (l 1) (l 2) (l 3) b) :
    T.contribution g ε (l, b) z = 0 := by simp [contribution, Geometry.piece, h]

theorem contribution_outside (o : b.Ordering l m)
    (y : Fin b.removed → X) (hy : y ∉ g.s.region b) (z : B × (Fin m → X)) :
    T.contribution g ε (l, b) (z.1, assemble o.e y z.2) = 0 := by
  apply T.contribution_of_illegal
  intro h
  have h' := Geometry.mem_region (l := l) (x := assemble o.e y z.2) h
  rw [o.fixed_assemble] at h'
  exact hy h'

end Terms
end UniqueCFT.Observation.Collision
end

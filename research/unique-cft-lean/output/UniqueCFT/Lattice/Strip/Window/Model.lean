module

public import UniqueCFT.Lattice.Strip.Window.Restriction
public import UniqueCFT.Lattice.Transfer.Limit
public import UniqueCFT.Lattice.PlaneSupport
public import UniqueCFT.Entropy.Kosaki.Transfer

/-! Two-copy charts for finite observations of the actual critical law.

The two buffer labels and the remaining exterior record are determined
by finite sets. All amplitudes, weights and vacuum corrections are
computed from the critical law. The two observations are the time-zero
restrictions of the same pair of independent full spin fields. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D
open Entropy.Transfer

/-- Two disjoint boundary records in a finite volume containing the pair. -/
structure Buffer (p : Pair) where
  volume : Finset PlaneSite
  first : Finset PlaneSite
  second : Finset PlaneSite
  contain : p.first ∪ p.second ⊆ volume
  separate : Disjoint first second
  outside : first ∪ second ⊆ volume \ (p.first ∪ p.second)

namespace Buffer

variable {p q : Pair}

/-- A larger sampled pair supplies the two buffer records. -/
def between (h₁ : p.first ⊆ q.first) (h₂ : p.second ⊆ q.second) (U : Finset PlaneSite)
    (hu : q.first ∪ q.second ⊆ U) : Buffer p where
  volume := U
  first := q.first \ p.first
  second := q.second \ p.second
  contain := (Finset.union_subset_union h₁ h₂).trans hu
  separate := q.disjoint.mono Finset.sdiff_subset Finset.sdiff_subset
  outside := by
    have hd := q.disjoint
    intro i hi
    grind [Finset.disjoint_left]

variable (b : Buffer p) (ν : CriticalState)

abbrev Boundary := Pattern b.first × Pattern b.second

abbrev Rest := Pattern ((b.volume \ (p.first ∪ p.second)) \ (b.first ∪ b.second))

abbrev Extra := Fiber.Spectator (Pattern p.first) (Pattern p.second)
  (Pattern b.first) (Pattern b.second) b.Rest

def records : Pattern (b.volume \ (p.first ∪ p.second)) ≃ b.Boundary × b.Rest :=
  exteriorPattern b.separate b.outside

/-- Canonical two-copy representation of the finite critical-law restriction. -/
def model : TwoCopy (p.restricted ν b.volume) b.Boundary b.Extra b.Rest :=
  (spinWeights (planeLaw ν) p.disjoint b.contain b.records (planeLaw_weight_pos ν)).model
    (planeLaw ν) p.disjoint b.contain b.records Fiber.doubleEquiv

/-- The chart is defined on the whole alphabet by strict finite energy. -/
def chart : VacuumChart (pair (planeLaw ν) b.volume b.volume) (b.model ν).vacuum :=
  (spinWeights (planeLaw ν) p.disjoint b.contain b.records (planeLaw_weight_pos ν)).chart
    (planeLaw ν) p.disjoint b.contain b.records Fiber.doubleEquiv (planeLaw_weight_pos ν)

end Buffer

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {ν : CriticalState}

theorem plane_preserving (ν : CriticalState) :
    MeasurePreserving planeRead ν.val.toMeasure (planeLaw ν).toMeasure :=
  ⟨measurable_planeRead, (ProbabilityMeasure.toMeasure_map ν.val).symm⟩

def observations (Z : UniqueCFT.Transfer.Copies μ ν) (n : ℕ) :=
  Prod.map planeRead planeRead ∘ Z.sample n

theorem observations_law (Z : UniqueCFT.Transfer.Copies μ ν) (n : ℕ) :
    MeasurePreserving (observations Z n) μ
      ((planeLaw ν).toMeasure.prod (planeLaw ν).toMeasure) :=
  ((plane_preserving ν).prod (plane_preserving ν)).comp (Z.law n)

/-- The two local records are read directly from the independent copies. -/
def draw (Z : UniqueCFT.Transfer.Copies μ ν) (n : ℕ) (U : Finset PlaneSite) :
    Draw μ (pair (planeLaw ν) U U) where
  left ω := readPattern U (observations Z n ω).1
  right ω := readPattern U (observations Z n ω).2
  measurable F := ((independent (planeLaw ν) U U).measurable F).comp
    (observations_law Z n).measurable
  integral F := by
    let d := independent (planeLaw ν) U U
    let f := fun w => F (d.left w) (d.right w)
    change (∫ ω, f (observations Z n ω) ∂μ) = _
    rw [← integral_map (observations_law Z n).measurable.aemeasurable
      (d.measurable F).aestronglyMeasurable, (observations_law Z n).map_eq]
    exact d.integral F

end UniqueCFT.StripWindow
end

module

public import UniqueCFT.Lattice.Narrow.GermMesh
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Actual finite records in the retained squares. The deleted sites lie in
the same physical tube for every mesh. All other retained squares and
their reports are outside the current untrimmed square. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow.Germ

open Set Metric Bornology QFTModel.Ising3D UniqueCFT.Entropy
open scoped Classical

variable {a l η δ : ℝ} {U : Set ℂ} {S T : Finset Site} {i j : PlaneSite} {x : Site}

/-- Projection in the original lattice axes. -/
def planePoint (a : ℝ) (x : Site) := point a (1, 0) x

theorem lift_planePoint (a : ℝ) (hx : x 0 = 0) :
    lift (planePoint a x) = latticePoint a x := by
  funext k
  fin_cases k <;> simp [lift, planePoint, point, Sweep.position, latticePoint, hx]

/-- The portion of an arbitrary plane record lying in one retained square. -/
def piece (U : Set ℂ) (l η a : ℝ) (i : PlaneSite) (S : Finset Site) : Finset Site :=
  S.filter fun x => planePoint a x ∈ core U l η i

/-- All retained sites, with the same finite set of labels for every mesh. -/
def retained (hU : IsBounded U) (hl : 0 < l) (η a : ℝ) (S : Finset Site) : Finset Site :=
  (cells hU hl).biUnion fun i => piece U l η a i S

theorem retained_subset (hU : IsBounded U) (hl : 0 < l) (η a : ℝ) (S : Finset Site) :
    retained hU hl η a S ⊆ S :=
  Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _

theorem deleted_tube (hU : IsBounded U) (hl : 0 < l) (hs : η < l / 2)
    (hS : ∀ x ∈ S, planePoint a x ∈ U)
    (hx : x ∈ S \ retained hU hl η a S) :
    point a (1, 0) x ∈ thickening η (seams hU hl) := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hx
  apply retreat hU hl hs
  refine ⟨hS x h₁, ?_⟩
  intro hm
  obtain ⟨k, hk, he⟩ := mem_iUnion₂.mp hm
  exact h₂ (Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨h₁, he⟩⟩)

theorem piece_inner (hS : ∀ x ∈ S, x 0 = 0) (hx : x ∈ piece U l η a i S) :
    dist (latticePoint a x) (lift (center l i)) ≤ l / 2 - η := by
  obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hx
  rw [← lift_planePoint _ (hS _ hi)]
  exact hp.2

theorem piece_footprint (hη : 0 < η) (hS : ∀ x ∈ S, x 0 = 0)
    (hx : x ∈ piece U l η a i S) : latticePoint a x ∈ footprint l η i :=
  mem_closedBall.mpr ((piece_inner hS hx).trans (by unfold outerRadius; linarith))

theorem outside_of_other (hl : 0 < l) (hη : 0 < η) (hij : i ≠ j) {y : Space}
    (hy : y ∈ footprint l η j) : l / 2 ≤ dist y (lift (center l i)) := by
  have he := mem_closedBall.mp hy
  unfold outerRadius at he
  linarith only [he, hη, centers_separated hl hij, dist_comm y (lift (center l i)),
    dist_triangle (lift (center l i)) y (lift (center l j))]

theorem outside_of_test (hU : IsBounded U) (hl : 0 < l) (hi : i ∈ cells hU hl)
    (hδ : l ≤ δ) {y : Space} (hy : ∀ z ∈ U, δ ≤ dist y (lift z)) :
    l / 2 ≤ dist y (lift (center l i)) := by
  obtain ⟨z, hz, he⟩ := (mem_cells hU hl).mp hi
  have ht := dist_index hl z
  rw [he, dist_comm] at ht
  linarith only [hδ, ht, hy z hz, dist_triangle y (lift (center l i)) (lift z)]

/-- The exterior contains every other piece, every other report and
the full support of a distant bulk test. -/
def exterior (hU : IsBounded U) (hl : 0 < l) (η a : ℝ) (i : PlaneSite)
    (S T : Finset Site) (H : PlaneSite → Finset Site) : Finset Site :=
  T ∪ ((cells hU hl).erase i).biUnion fun j => piece U l η a j S ∪ H j

theorem exterior_outer (hU : IsBounded U) (hl : 0 < l) (hη : 0 < η)
    (hi : i ∈ cells hU hl) (hδ : l ≤ δ) (hS : ∀ x ∈ S, x 0 = 0)
    (hT : ∀ y ∈ T, ∀ z ∈ U, δ ≤ dist (latticePoint a y) (lift z))
    {H : PlaneSite → Finset Site}
    (hH : ∀ j ∈ cells hU hl, ∀ y ∈ H j, latticePoint a y ∈ shell l η j)
    (hx : x ∈ exterior hU hl η a i S T H) :
    l / 2 ≤ dist (latticePoint a x) (lift (center l i)) := by
  rcases Finset.mem_union.mp hx with ht | hrest
  · exact outside_of_test hU hl hi hδ (hT x ht)
  obtain ⟨j, hj, hm⟩ := Finset.mem_biUnion.mp hrest
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
  apply outside_of_other hl hη hne.symm
  rcases Finset.mem_union.mp hm with h | h
  · exact piece_footprint hη hS h
  · exact shell_subset (hH j hmem x h)

end UniqueCFT.Narrow.Germ
end

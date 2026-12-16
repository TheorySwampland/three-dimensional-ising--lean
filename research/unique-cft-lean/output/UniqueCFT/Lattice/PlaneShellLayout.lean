module

public import UniqueCFT.Lattice.PlaneShellGeometry
public import UniqueCFT.Lattice.Record.Product
import Mathlib.Tactic.Linarith

/-!
# The two enlarged endpoints and their records

The endpoints include all unpinned sites on the appropriate sides of
the planar buffer. The two strips are subsets of the remaining plane.
Both upper shells are truncated by the same finite free box.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.PlaneShell.Geometry

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Record
open scoped Classical

variable (G : Geometry)

def core (n : ℕ) (k : Finset PlaneSite) : Finset PlaneSite :=
  (planeBox n \ k).filter (fun p => G.level (planeEmbed p) ≤ G.a)

def exterior (n : ℕ) (k : Finset PlaneSite) : Finset PlaneSite :=
  (planeBox n \ k).filter (fun p => 15 * G.a ≤ G.level (planeEmbed p))

def middle (n : ℕ) (k : Finset PlaneSite) : Finset PlaneSite :=
  (planeBox n \ k) \ (G.core n k ∪ G.exterior n k)

def nearStrip (n : ℕ) (k : Finset PlaneSite) : Finset PlaneSite :=
  (G.middle n k).filter (fun p => G.level (planeEmbed p) ≤ 6 * G.a)

def farStrip (n : ℕ) (k : Finset PlaneSite) : Finset PlaneSite :=
  (G.middle n k).filter (fun p => 10 * G.a ≤ G.level (planeEmbed p))

def nearShell (n : ℕ) : Finset ↥(box n) := (upper n).filter (fun i => G.nearBand i.val)

def farShell (n : ℕ) : Finset ↥(box n) := (upper n).filter (fun i => G.farBand i.val)

def shells (n : ℕ) : Finset ↥(box n) := G.nearShell n ∪ G.farShell n

variable {n : ℕ} {k P Q : Finset PlaneSite} {p : PlaneSite}

theorem core_mem (hp : p ∈ G.core n k) : G.level (planeEmbed p) ≤ G.a :=
  (Finset.mem_filter.mp hp).2

theorem exterior_mem (hp : p ∈ G.exterior n k) : 15 * G.a ≤ G.level (planeEmbed p) :=
  (Finset.mem_filter.mp hp).2

theorem middle_mem (hp : p ∈ G.middle n k) :
    G.a < G.level (planeEmbed p) ∧ G.level (planeEmbed p) < 15 * G.a := by
  obtain ⟨hi, hn⟩ := Finset.mem_sdiff.mp hp
  exact ⟨lt_of_not_ge fun h => hn (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h⟩)),
    lt_of_not_ge fun h => hn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, h⟩))⟩

theorem mem_middle (hp : p ∈ planeBox n \ k)
    (hl : G.a < G.level (planeEmbed p)) (hu : G.level (planeEmbed p) < 15 * G.a) :
    p ∈ G.middle n k := by
  refine Finset.mem_sdiff.mpr ⟨hp, ?_⟩
  intro h
  exact (Finset.mem_union.mp h).elim (fun h => hl.not_ge (G.core_mem h))
    (fun h => hu.not_ge (G.exterior_mem h))

theorem core_contains (hp : P ⊆ planeBox n \ k)
    (h : ∀ i ∈ P, G.level (planeEmbed i) ≤ G.a) : P ⊆ G.core n k :=
  fun i hi => Finset.mem_filter.mpr ⟨hp hi, h i hi⟩

theorem exterior_contains (hq : Q ⊆ planeBox n \ k)
    (h : ∀ i ∈ Q, 15 * G.a ≤ G.level (planeEmbed i)) : Q ⊆ G.exterior n k :=
  fun i hi => Finset.mem_filter.mpr ⟨hq hi, h i hi⟩

theorem layout (hk : k ⊆ planeBox n) :
    Layout n k (G.core n k) (G.exterior n k) (G.middle n k) where
  pins := hk
  left := Finset.filter_subset _ _
  right := Finset.filter_subset _ _
  disjoint := Finset.disjoint_left.mpr fun _ hi hj => by
    linarith [G.gap_large, G.core_mem hi, G.exterior_mem hj]
  middle := rfl

theorem nearScreen (n : ℕ) (k : Finset PlaneSite) :
    Screen (G.middle n k) (G.nearStrip n k) (G.shells n) (G.nearShell n) :=
  ⟨Finset.filter_subset _ _, Finset.subset_union_left⟩

theorem farScreen (n : ℕ) (k : Finset PlaneSite) :
    Screen (G.middle n k) (G.farStrip n k) (G.shells n) (G.farShell n) :=
  ⟨Finset.filter_subset _ _, Finset.subset_union_right⟩

theorem shells_upper (n : ℕ) : G.shells n ⊆ upper n :=
  Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)

theorem shells_mem {i : ↥(box n)} (hi : i ∈ G.shells n) :
    G.nearBand i.val ∨ G.farBand i.val :=
  (Finset.mem_union.mp hi).imp (fun (h : i ∈ G.nearShell n) => (Finset.mem_filter.mp h).2)
    (fun (h : i ∈ G.farShell n) => (Finset.mem_filter.mp h).2)

theorem nearBand_strip (hp : p ∈ planeBox n \ k) (h : G.nearBand (planeEmbed p)) :
    p ∈ G.nearStrip n k := by
  rw [nearBand, nearScore_plane] at h
  obtain ⟨h₁, h₂⟩ := h
  exact Finset.mem_filter.mpr ⟨G.mem_middle hp (by linarith [G.gap_large])
    (by linarith [G.gap_large]), by linarith [G.gap_large]⟩

theorem farBand_strip (hp : p ∈ planeBox n \ k) (h : G.farBand (planeEmbed p)) :
    p ∈ G.farStrip n k := by
  rw [farBand, farScore_plane] at h
  obtain ⟨h₁, h₂⟩ := h
  exact Finset.mem_filter.mpr ⟨G.mem_middle hp (by linarith [G.gap_large])
    (by linarith [G.gap_large]), by linarith [G.gap_large]⟩

end UniqueCFT.PlaneShell.Geometry
end

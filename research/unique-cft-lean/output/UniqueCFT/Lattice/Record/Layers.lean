module

public import UniqueCFT.Lattice.Record.Height
public import UniqueCFT.Lattice.Record.Odds
import IsingI.Harnack.Cut

/-!
# Two integer levels with separated recording strips

At scale R take the inner endpoint through R and the outer endpoint
from 7R onward. The upper records lie at 2R and 6R. Between the plane
strips there remains a gap of at least 2R. The construction uses only
sites of the current box, including when a level misses it entirely.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Record

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid

structure Layers (n : ℕ) (k : Finset PlaneSite) where
  pins : k ⊆ planeBox n
  height : Height
  scale : ℕ
  pos : 0 < scale

namespace Layers

variable {n : ℕ} {k : Finset PlaneSite} (P : Layers n k)

def inner := (planeBox n \ k).filter fun u => P.height (planeEmbed u) ≤ P.scale
def outer := (planeBox n \ k).filter fun u => 7 * P.scale ≤ P.height (planeEmbed u)
def rest := (planeBox n \ k) \ (P.inner ∪ P.outer)

theorem layout : Layout n k P.inner P.outer P.rest where
  pins := P.pins
  left := Finset.filter_subset _ _
  right := Finset.filter_subset _ _
  disjoint := Finset.disjoint_left.mpr fun u hi ho => by
    have h := (Finset.mem_filter.mp hi).2
    have h' := (Finset.mem_filter.mp ho).2
    have := P.pos
    omega
  middle := rfl

def innerStrip := P.rest.filter fun u => P.height (planeEmbed u) ≤ 3 * P.scale
def outerStrip := P.rest.filter fun u => 5 * P.scale ≤ P.height (planeEmbed u)
def innerShell := (upper n).filter fun i => P.height i.val = 2 * P.scale
def outerShell := (upper n).filter fun i => P.height i.val = 6 * P.scale
def shells := P.innerShell ∪ P.outerShell

theorem left : Screen P.rest P.innerStrip P.shells P.innerShell :=
  ⟨Finset.filter_subset _ _, Finset.subset_union_left⟩
theorem right : Screen P.rest P.outerStrip P.shells P.outerShell :=
  ⟨Finset.filter_subset _ _, Finset.subset_union_right⟩

theorem shells_sub : P.shells ⊆ upper n :=
  Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)

theorem shells_height {i : ↥(box n)} (hi : i ∈ P.shells) :
    P.height i.val = 2 * P.scale ∨ P.height i.val = 6 * P.scale :=
  by
    rcases Finset.mem_union.mp hi with h | h
    · exact Or.inl (Finset.mem_filter.mp h).2
    · exact Or.inr (Finset.mem_filter.mp h).2

theorem ends_height {j : ↥(box n)} (hj : j ∈ P.layout.ends) :
    P.height j.val ≤ P.scale ∨ 7 * P.scale ≤ P.height j.val := by
  rcases Finset.mem_union.mp hj with hi | ho
  · obtain ⟨u, hu⟩ := (mem_planeBlock_iff P.layout.left_sub _).mp hi
    exact Or.inl (hu ▸ (Finset.mem_filter.mp u.prop).2)
  · obtain ⟨u, hu⟩ := (mem_planeBlock_iff P.layout.right_sub _).mp ho
    exact Or.inr (hu ▸ (Finset.mem_filter.mp u.prop).2)

theorem left_height {i : ↥(box n)} (hi : i ∈ P.left.support P.layout) :
    P.height i.val ≤ 3 * P.scale := by
  rcases Finset.mem_union.mp hi with h | h
  · obtain ⟨u, hu⟩ := (mem_planeBlock_iff _ _).mp h
    rw [← hu]
    exact (Finset.mem_filter.mp u.prop).2
  · have h' : P.height i.val = 2 * P.scale := (Finset.mem_filter.mp h).2
    omega

theorem right_height {i : ↥(box n)} (hi : i ∈ P.right.support P.layout.swap) :
    5 * P.scale ≤ P.height i.val := by
  rcases Finset.mem_union.mp hi with h | h
  · obtain ⟨u, hu⟩ := (mem_planeBlock_iff _ _).mp h
    rw [← hu]
    exact (Finset.mem_filter.mp u.prop).2
  · have h' : P.height i.val = 6 * P.scale := (Finset.mem_filter.mp h).2
    omega

def leftCut : ShellCut P.layout P.left := by
  have hr := P.pos
  refine cutOfHeight P.layout P.left P.height (fun r => r ≤ 2 * P.scale) (2 * P.scale)
    (by intros; omega) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    omega
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    omega
  · intro i hi h
    exact Finset.mem_filter.mpr ⟨hi, by omega⟩
  · intro i hi h
    exact Finset.mem_filter.mpr ⟨P.shells_sub hi, by have := P.shells_height hi; omega⟩
  · exact fun _ hi h => Finset.mem_filter.mpr ⟨hi,h⟩

def rightCut : ShellCut P.layout.swap P.right := by
  have hr := P.pos
  refine cutOfHeight P.layout.swap P.right P.height (fun r => 6 * P.scale ≤ r) (6 * P.scale)
    (by intros; omega) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    omega
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    omega
  · intro i hi h
    exact Finset.mem_filter.mpr ⟨hi, by omega⟩
  · intro i hi h
    exact Finset.mem_filter.mpr ⟨P.shells_sub hi, by have := P.shells_height hi; omega⟩
  · exact fun _ hi h => Finset.mem_filter.mpr ⟨hi,h⟩

theorem shell_distance (i : ↥(box n)) (hi : i ∈ P.shells)
    (j : ↥(box n)) (hj : j ∈ P.layout.ends) :
    P.scale ≤ latticeRadius (j.val - i.val) := by
  have h := P.height.lipschitz j.val i.val
  have h' := P.height.lipschitz i.val j.val
  rw [IsingI.Harnack.radius_symm i.val] at h'
  have hs := P.shells_height hi
  have he := P.ends_height hj
  omega

theorem strip_distance (i : ↥(box n)) (hi : i ∈ P.left.support P.layout)
    (j : ↥(box n)) (hj : j ∈ P.right.support P.layout.swap) :
    P.scale ≤ latticeRadius (j.val - i.val) := by
  have h := P.height.lipschitz j.val i.val
  have hl := P.left_height hi
  have hr := P.right_height hj
  omega

end Layers
end UniqueCFT.Record
end

module

public import UniqueCFT.Lattice.Transfer.CriticalProxy

/-! One reflected cut for an operator supported on two planar patches.
Distance to the nearer center gives a common separator, even when the
patches or their observation shells overlap. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Proxy

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT UniqueCFT.Record UniqueCFT.Entropy UniqueCFT.Mixing
open UniqueCFT.Transfer (nearCube mem_nearCube upperOutside)
open scoped Classical

structure Cut (n : ℕ) (U : Finset PlaneSite) where
  inside : U ⊆ planeBox n
  first : PlaneSite
  second : PlaneSite
  radius : ℕ
  pos : 0 < radius
  small : ∀ i ∈ U, latticeRadius (planeEmbed i - planeEmbed first) ≤ radius ∨
    latticeRadius (planeEmbed i - planeEmbed second) ≤ radius

namespace Cut

variable {n : ℕ} {U : Finset PlaneSite} (P : Cut n U)

include P in
theorem layout : Layout n ∅ U ∅ (planeBox n \ U) where
  pins := Finset.empty_subset _
  left := by simpa using P.inside
  right := Finset.empty_subset _
  disjoint := by simp
  middle := by simp

def height := Height.distance {P.first, P.second} 0

theorem height_val (x : Site) :
    P.height x = min (latticeRadius (x - planeEmbed P.first))
      (latticeRadius (x - planeEmbed P.second)) := by
  simp [height, Height.distance]

theorem inside_height {i : PlaneSite} (hi : i ∈ U) :
    P.height (planeEmbed i) ≤ P.radius := by
  rw [P.height_val, min_le_iff]
  exact P.small i hi

def strip := (planeBox n \ U).filter fun i => P.height (planeEmbed i) ≤ 2 * P.radius
def exterior := (upper n).filter fun i => 2 * P.radius ≤ P.height i.val
def level := (upper n).filter fun i => P.height i.val = 2 * P.radius

theorem exterior_sub : P.exterior ⊆ upper n := Finset.filter_subset _ _

theorem screen : Screen (planeBox n \ U) P.strip P.exterior P.level := by
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro i hi
  obtain ⟨hu, hf⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hu, hf.symm.le⟩

def cut : ShellCut P.layout P.screen :=
  cutOfHeight P.layout P.screen P.height (fun r => r ≤ 2 * P.radius) (2 * P.radius)
    (by intros; omega)
    (fun _ hi => by
      have hr := P.pos
      have hs := P.inside_height hi
      omega)
    (by simp)
    (fun _ hi h => Finset.mem_filter.mpr ⟨hi, h⟩)
    (fun _ hi h => Finset.mem_filter.mpr
      ⟨P.exterior_sub hi, le_antisymm h (Finset.mem_filter.mp hi).2⟩)
    (fun _ hi h => Finset.mem_filter.mpr ⟨hi, h⟩)

def support := shellSupport (P.screen.strip.trans P.layout.middle_sub) P.level

theorem local_support {i : ↥(box n)} (hi : i ∈ P.support) :
    i.val ∈ nearCube P.first P.radius ∪ nearCube P.second P.radius := by
  rw [Finset.mem_union, mem_nearCube, mem_nearCube, ← min_le_iff, ← P.height_val]
  rcases Finset.mem_union.mp hi with h | h
  · rcases Finset.mem_union.mp h with h | h
    · obtain ⟨u, hu⟩ := (mem_planeBlock_iff _ _).mp h
      rw [← hu]
      exact (Finset.mem_filter.mp u.prop).2
    exact (Finset.mem_filter.mp h).2.le
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp h
  change P.height ((foldedBox n 0).flip j).val ≤ _
  rw [foldedBox_flip_val, P.height.reflected]
  exact (Finset.mem_filter.mp hj).2.le

theorem ends_small {i : ↥(box n)} (hi : i ∈ P.layout.ends) : P.height i.val ≤ P.radius := by
  rcases Finset.mem_union.mp hi with h | h
  · obtain ⟨u, hu⟩ := (mem_planeBlock_iff _ _).mp h
    rw [← hu]
    exact P.inside_height u.prop
  obtain ⟨u, _⟩ := (mem_planeBlock_iff _ _).mp h
  exact (Finset.notMem_empty u.val u.prop).elim

theorem exterior_iff {i : ↥(box n)} :
    i ∈ P.exterior ↔ upperOutside P.first P.radius i.val ∧ upperOutside P.second P.radius i.val := by
  rw [exterior, Finset.mem_filter, P.height_val, le_min_iff, upper, foldedBox_mem_side]
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩

theorem separated (i : ↥(box n)) (hi : i ∈ P.layout.ends)
    (j : ↥(box n)) (hj : j ∈ P.exterior) :
    P.radius ≤ latticeRadius (j.val - i.val) := by
  have := P.ends_small hi
  have := P.height.lipschitz j.val i.val
  have := (Finset.mem_filter.mp hj).2
  omega

end Cut

end StressTensor.IsingIII.EvenPair.Proxy
end

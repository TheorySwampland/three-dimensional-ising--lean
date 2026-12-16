module

public import UniqueCFT.Lattice.Record.Height
public import UniqueCFT.Lattice.Record.Reading
import UniqueCFT.Lattice.Mirror.Cover.Predict
import UniqueCFT.Lattice.ExternalField.Separated
import IsingI.Harnack.Cut

/-!
# A single shell cutting off the entire upper exterior

The height is distance from a point of the zero plane. This gives the
same factorization in boxes of arbitrary size, even if truncated at a wall.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Record

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Entropy Mixing
open scoped Classical

structure ProxyCut (n : ℕ) (U : Finset PlaneSite) where
  inside : U ⊆ planeBox n
  center : PlaneSite
  radius : ℕ
  pos : 0 < radius
  small : ∀ i ∈ U, latticeRadius (planeEmbed i - planeEmbed center) ≤ radius

namespace ProxyCut

variable {n : ℕ} {U : Finset PlaneSite} (P : ProxyCut n U)

include P in
theorem layout : Layout n ∅ U ∅ (planeBox n \ U) where
  pins := Finset.empty_subset _
  left := by simpa using P.inside
  right := Finset.empty_subset _
  disjoint := by simp
  middle := by simp

def height := Height.distance {P.center} 0

theorem height_val (x : Site) :
    P.height x = latticeRadius (x - planeEmbed P.center) := by
  simp [height, Height.distance]

def strip := (planeBox n \ U).filter fun i => P.height (planeEmbed i) ≤ 2 * P.radius
def exterior := (upper n).filter fun i => 2 * P.radius ≤ P.height i.val
def level := (upper n).filter fun i => P.height i.val = 2 * P.radius

theorem exterior_sub : P.exterior ⊆ upper n := Finset.filter_subset _ _

theorem screen : Screen (planeBox n \ U) P.strip P.exterior P.level := by
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro i hi
  obtain ⟨hu, hf⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hu, le_of_eq hf.symm⟩

def cut : ShellCut P.layout P.screen := by
  refine cutOfHeight P.layout P.screen P.height (fun r => r ≤ 2 * P.radius) (2 * P.radius)
    (by intros; omega) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have := P.small i hi
    rw [P.height_val]
    have := P.pos
    omega
  · simp
  · exact fun _ hi h => Finset.mem_filter.mpr ⟨hi, h⟩
  · intro i hi h
    exact Finset.mem_filter.mpr ⟨P.exterior_sub hi, le_antisymm h (Finset.mem_filter.mp hi).2⟩
  · exact fun _ hi h => Finset.mem_filter.mpr ⟨hi, h⟩

def support := shellSupport (P.screen.strip.trans P.layout.middle_sub) P.level

theorem local_support {i : ↥(box n)} (hi : i ∈ P.support) :
    latticeRadius (i.val - planeEmbed P.center) ≤ 2 * P.radius := by
  rw [← P.height_val]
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

theorem ends_small {i : ↥(box n)} (hi : i ∈ P.layout.ends) :
    latticeRadius (i.val - planeEmbed P.center) ≤ P.radius := by
  rcases Finset.mem_union.mp hi with h | h
  · obtain ⟨u, hu⟩ := (mem_planeBlock_iff _ _).mp h
    rw [← hu]
    exact P.small u.val u.prop
  obtain ⟨u, _⟩ := (mem_planeBlock_iff _ _).mp h
  exact (Finset.notMem_empty u.val u.prop).elim

theorem exterior_iff {i : ↥(box n)} :
    i ∈ P.exterior ↔ 0 < i.val 0 ∧
      2 * P.radius ≤ latticeRadius (i.val - planeEmbed P.center) := by
  rw [exterior, Finset.mem_filter, P.height_val, upper, foldedBox_mem_side]

theorem separated (i : ↥(box n)) (hi : i ∈ P.layout.ends)
    (j : ↥(box n)) (hj : j ∈ P.exterior) :
    P.radius ≤ latticeRadius (j.val - i.val) := by
  have ht := IsingI.Harnack.radius_triangle j.val i.val (planeEmbed P.center)
  have := P.ends_small hi
  have := (P.exterior_iff.mp hj).2
  omega

theorem exists_bound (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 1 ≤ C ∧
      ∀ {n U} (P : ProxyCut n U), b ≤ P.radius → BackgroundBound P.exterior P.layout.ends C := by
  obtain ⟨b, C, hb, hc, h⟩ := exists_separated_crossRatio ν 1 (by decide)
  refine ⟨b, C, hb, hc, fun {_ _} P hr => ⟨hc, fun g => crossRatio_reverse ?_⟩⟩
  exact h _ (planeEmbed P.center) _ hr _ _
    (fun i hi => by simpa using P.ends_small hi) P.separated g

end ProxyCut
end UniqueCFT.Record
end

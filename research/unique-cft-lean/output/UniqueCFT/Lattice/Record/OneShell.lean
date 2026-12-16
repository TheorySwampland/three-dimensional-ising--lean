module

public import UniqueCFT.Lattice.Record.Close
public import UniqueCFT.Lattice.Record.Height
import IsingI.Harnack.Cut

/-!
# One shell around a measured patch

Use the distance to the actual classical patch S. The quantum endpoint
contains all unfixed plane sites at distance at least 3R. Its vector only
reads the strip at distance at least R and the two shell records at 2R.
The unobserved part of the plane can touch S.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Record

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack (radius_symm)

structure OneShell (n : ℕ) (k S : Finset PlaneSite) where
  pins : k ⊆ planeBox n
  patch : S ⊆ planeBox n \ k
  scale : ℕ
  pos : 0 < scale

namespace OneShell

variable {n : ℕ} {k S : Finset PlaneSite} (P : OneShell n k S)

def height := Height.distance S (7 * P.scale)
def far := (planeBox n \ k).filter fun u => 3 * P.scale ≤ P.height (planeEmbed u)
def rest := (planeBox n \ k) \ (P.far ∪ S)
def strip := P.rest.filter fun u => P.scale ≤ P.height (planeEmbed u)
def shell := (upper n).filter fun i => P.height i.val = 2 * P.scale

theorem zero {u : PlaneSite} (hu : u ∈ S) : P.height (planeEmbed u) = 0 :=
  Height.distance_zero _ hu

theorem layout : Layout n k P.far S P.rest where
  pins := P.pins
  left := Finset.filter_subset _ _
  right := P.patch
  disjoint := Finset.disjoint_left.mpr fun u hi hu => by
    have h := (Finset.mem_filter.mp hi).2
    rw [P.zero hu] at h
    have := P.pos
    omega
  middle := rfl

theorem screen : Screen P.rest P.strip P.shell P.shell :=
  ⟨Finset.filter_subset _ _, Finset.Subset.refl _⟩

theorem upper_shell : P.shell ⊆ upper n := Finset.filter_subset _ _

def cut : ShellCut P.layout P.screen := by
  have hr := P.pos
  refine cutOfHeight P.layout P.screen P.height (fun r => 2 * P.scale ≤ r) (2 * P.scale)
    (by intros; omega) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    omega
  · intro i hi
    rw [P.zero hi]
    omega
  · intro i hi h
    exact Finset.mem_filter.mpr ⟨hi, by omega⟩
  · exact fun _ hi _ => hi
  · exact fun _ hi h => Finset.mem_filter.mpr ⟨hi,h⟩

theorem shell_distance (i : ↥(box n)) (hi : i ∈ P.shell)
    (j : ↥(box n)) (hj : j ∈ P.layout.ends) :
    P.scale ≤ latticeRadius (j.val - i.val) := by
  have h : P.height i.val = 2 * P.scale := (Finset.mem_filter.mp hi).2
  rcases Finset.mem_union.mp hj with hu | hs
  · obtain ⟨u, he⟩ := (mem_planeBlock_iff _ _).mp hu
    have hd : 3 * P.scale ≤ P.height j.val := he ▸ (Finset.mem_filter.mp u.prop).2
    have := P.height.lipschitz j.val i.val
    omega
  · obtain ⟨u, he⟩ := (mem_planeBlock_iff _ _).mp hs
    have hd : P.height j.val = 0 := he ▸ P.zero u.prop
    have hl := P.height.lipschitz i.val j.val
    rw [radius_symm] at hl
    omega

def records := shellSupport (P.screen.strip.trans P.layout.middle_sub) P.shell

theorem records_height {j : ↥(box n)} (hj : j ∈ P.records) : P.scale ≤ P.height j.val := by
  rcases Finset.mem_union.mp hj with h | h
  · rcases Finset.mem_union.mp h with h | h
    · obtain ⟨u, he⟩ := (mem_planeBlock_iff _ _).mp h
      rw [← he]
      exact (Finset.mem_filter.mp u.prop).2
    · have he : P.height j.val = 2 * P.scale := (Finset.mem_filter.mp h).2
      omega
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp h
    have he : P.height i.val = 2 * P.scale := (Finset.mem_filter.mp hi).2
    change P.scale ≤ P.height ((foldedBox n 0).flip i).val
    rw [foldedBox_flip_val, P.height.reflected, he]
    omega

theorem records_distance (i : ↥(box n)) (hi : i ∈ planeBlock P.layout.right_sub)
    (j : ↥(box n)) (hj : j ∈ P.records) :
    P.scale ≤ latticeRadius (j.val - i.val) := by
  obtain ⟨u, he⟩ := (mem_planeBlock_iff _ _).mp hi
  have hx : P.height i.val = 0 := he ▸ P.zero u.prop
  have hd := P.height.lipschitz j.val i.val
  rw [hx, zero_add] at hd
  exact (P.records_height hj).trans hd

theorem shell_bounded {d : ℕ} {o : Site}
    (hs : ∀ u ∈ S, latticeRadius (planeEmbed u - o) ≤ d * P.scale)
    (i : ↥(box n)) (hi : i ∈ P.shell) :
    latticeRadius (i.val - o) ≤ (d+2) * P.scale := by
  have h : P.height i.val = 2 * P.scale := (Finset.mem_filter.mp hi).2
  have hr := P.pos
  have hx : P.height i.val < 7 * P.scale := by omega
  refine (Height.distance_bounded hs i.val hx).trans_eq ?_
  rw [add_mul, add_comm (d * _)]
  exact congrArg (· + d * P.scale) h

end OneShell
end UniqueCFT.Record
end

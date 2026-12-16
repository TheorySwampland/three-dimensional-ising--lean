module

public import UniqueCFT.Lattice.Report.LocalRing
public import IsingI.Harnack.Cut
public import NonzeroQFT.AtlasUpperCubeGeometry

/-! Lattice support charged by a closed walk. Its vertices may
be surrounded by a four-cell neighborhood. The eight additional
units pay for entering and leaving the support of another reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius latticeRadius_eq_zero mem_box_iff_latticeRadius_le box_card_cast)
open IsingI.Harnack (radius_triangle radius_symm)
open scoped Classical Topology

variable {p q u x y z i : Site} {S T E F : Finset Site} {n m l k : ℕ}

inductive Trace : Site → Site → Finset Site → ℕ → Prop
  | single (p : Site) : Trace p p {p} 0
  | next (x : Site) {y z : Site} {S : Finset Site} {m : ℕ} (h : Trace y z S m) :
      Trace x z (insert x S) (latticeRadius (x-y) + m)

def Cover (p : Site) (E : Finset Site) (m : ℕ) : Prop :=
  ∃ S l, Trace p p S l ∧ E ⊆ S.biUnion (fun z => around z 4) ∧ l + 8 ≤ m

namespace Trace

theorem start (h : Trace x y S m) : x ∈ S := by
  cases h <;> simp

theorem stop (h : Trace x y S m) : y ∈ S := by
  induction h with
  | single => simp
  | next _ _ ih => exact Finset.mem_insert_of_mem ih

theorem append (h : Trace x y S m) (g : Trace y z T n) :
    Trace x z (S ∪ T) (m+n) := by
  induction h with
  | single y => simpa only [Finset.singleton_union,Finset.insert_eq_of_mem g.start,
      zero_add] using g
  | next x _ ih =>
    rw [Finset.insert_union,add_assoc]
    exact Trace.next x (ih g)

theorem reverse (h : Trace x y S m) : Trace y x S m := by
  induction h with
  | single y => exact single y
  | @next x y z S m h ih =>
    have hh := ih.append (Trace.next y (Trace.single x))
    rw [add_zero,radius_symm y x,add_comm m,
      Finset.union_insert,Finset.union_singleton,Finset.insert_eq_of_mem
        (Finset.mem_insert_of_mem h.start)] at hh
    exact hh

end Trace

end UniqueCFT.Report.Polymer
end

module

public import UniqueCFT.Lattice.PlaneInnerChart
public import UniqueCFT.Lattice.PlaneRecordFactor
public import UniqueCFT.Lattice.Strip.Window.Overwrite

/-!
# The same spin replacements in complementary window coordinates

Switching the two windows places any interior patch of each copy in
the corresponding exterior of the switched pair. The updated sites
and the reference ring are preserved exactly.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Kosaki QFTModel.Ising3D

abbrev Pair.flip (p : Pair) : Pair := ⟨p.second, p.first, p.disjoint.symm⟩

namespace Patch

variable {U V : Finset PlaneSite} (s : Patch U)

abbrev enlarge (h : U ⊆ V) : Patch V where
  sites := s.sites
  ring := s.ring
  inside := s.inside.trans h
  outside := s.outside.trans (Finset.sdiff_subset_sdiff h (Finset.Subset.refl _))

def writePlane (x : PlaneSite → Bool) (i : Pattern s.sites) (z : PlaneSite) :=
  if h : z ∈ s.sites then i ⟨z,h⟩ else x z

theorem read_writePlane (x : PlaneSite → Bool) (i : Pattern s.sites) :
    readPattern U (s.writePlane x i) = s.write (readPattern U x) i := by
  funext z
  rw [write_apply]
  rfl

theorem read_writePlane_disjoint (hd : Disjoint V s.sites)
    (x : PlaneSite → Bool) (i : Pattern s.sites) :
    readPattern V (s.writePlane x i) = readPattern V x := by
  funext z
  exact dite_eq_right (Finset.disjoint_left.mp hd z.prop)

theorem read_writePlane_sites (x : PlaneSite → Bool) (i : Pattern s.sites) :
    readPattern s.sites (s.writePlane x i) = i :=
  funext fun z => dite_eq_left z.prop

theorem read_writePlane_rest (x : PlaneSite → Bool) (i : Pattern s.sites) (V : Finset PlaneSite) :
    readPattern (V \ s.sites) (s.writePlane x i) = readPattern (V \ s.sites) x :=
  s.read_writePlane_disjoint disjoint_sdiff_self_left x i

end Patch

namespace Buffer

variable {p : Pair} (b : Buffer p)

abbrev flip : Buffer p.flip where
  volume := b.volume
  first := b.first
  second := b.second
  contain := by
    change p.second ∪ p.first ⊆ _
    rw [Finset.union_comm p.second p.first]
    exact b.contain
  separate := b.separate
  outside := by
    change _ ⊆ b.volume \ (p.second ∪ p.first)
    rw [Finset.union_comm p.second p.first]
    exact b.outside

theorem inner_left : p.first ⊆ b.volume \ p.second :=
  fun _ h => Finset.mem_sdiff.mpr ⟨b.first_subset h, Finset.disjoint_left.mp p.disjoint h⟩

theorem inner_right : p.second ⊆ b.volume \ p.first :=
  fun _ h => Finset.mem_sdiff.mpr ⟨b.second_subset h, Finset.disjoint_right.mp p.disjoint h⟩

end Buffer

namespace Pair

variable {p : Pair} (s : Patch p.first) (t : Patch p.second) (ν : CriticalState)

def innerSplit : (Pattern p.first × Pattern p.second) ≃
    (Pattern s.sites × Pattern t.sites) × s.Fixed × t.Fixed :=
  Mutual.regroup s.divide t.divide

def innerProb (d : s.Fixed × t.Fixed) (i : Pattern s.sites × Pattern t.sites) :=
  s.prob ν d.1 i.1 * t.prob ν d.2 i.2

theorem innerProb_pos (d : s.Fixed × t.Fixed) (i : Pattern s.sites × Pattern t.sites) :
    0 < innerProb s t ν d i := mul_pos (s.prob_pos _ _ _) (t.prob_pos _ _ _)

theorem sum_innerProb (d : s.Fixed × t.Fixed) : ∑ i, innerProb s t ν d i = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [innerProb, ← Finset.mul_sum, Patch.sum_prob, mul_one]

def innerGenerator : Generator (Pattern p.first × Pattern p.second) :=
  Update.conditional (innerSplit s t) (innerProb s t ν)

theorem innerSplit_read (x y : PlaneSite → Bool) :
    innerSplit s t (readPattern p.first x, readPattern p.second y) =
      ((readPattern s.sites x, readPattern t.sites y),
        readPattern (p.first \ s.sites) x, readPattern (p.second \ t.sites) y) := rfl

end Pair
end UniqueCFT.StripWindow
end

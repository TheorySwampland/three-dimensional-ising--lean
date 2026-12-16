module

public import UniqueCFT.Lattice.Strip.Window.Conditional
public import UniqueCFT.Lattice.Strip.Window.Record
public import UniqueCFT.Entropy.PlaneRestriction

/-! Local exterior resampling on the actual critical plane.

The updated sites and the ring used to condition their reference law
are chosen independently in the two copies. Taking an empty patch in
one copy gives a single-copy update. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open QFTModel.Ising3D

structure Patch (U : Finset PlaneSite) where
  sites : Finset PlaneSite
  ring : Finset PlaneSite
  inside : sites ⊆ U
  outside : ring ⊆ U \ sites

namespace Patch

variable {U : Finset PlaneSite} (s : Patch U)

def empty (U : Finset PlaneSite) : Patch U :=
  ⟨∅, ∅, Finset.empty_subset _, Finset.empty_subset _⟩

abbrev Fixed := Pattern (U \ s.sites)

def divide : Pattern U ≃ Pattern s.sites × s.Fixed := Mutual.subsetSplit s.inside

def reference (d : s.Fixed) : Pattern s.ring := (Mutual.subsetSplit s.outside d).1

theorem reference_read (x : PlaneSite → Bool) :
    s.reference (readPattern (U \ s.sites) x) = readPattern s.ring x := rfl

theorem separate : Disjoint s.ring s.sites := by
  have hs := s.outside
  rw [Finset.disjoint_left]
  grind

variable (ν : CriticalState)

/-- The conditional law uses only the chosen reference ring. -/
def prob (d : s.Fixed) (i : Pattern s.sites) :=
  weight (PinnedLaw (planeLaw ν) (s.reference d)) i

theorem prob_pos (d : s.Fixed) (i : Pattern s.sites) : 0 < s.prob ν d i := by
  have hp := planeLaw_weight_pos ν ((split s.separate rfl).symm (s.reference d, i))
  rw [weight_split] at hp
  exact pos_of_mul_pos_right hp (weight_nonneg _ _)

theorem sum_prob (d : s.Fixed) : ∑ i, s.prob ν d i = 1 := sum_weight _ _

end Patch

namespace Buffer

set_option synthInstance.maxSize 512

variable {p : Pair} (b : Buffer p) (s : Patch (b.volume \ p.first))
    (t : Patch (b.volume \ p.second)) (ν : CriticalState)

def separatePatch : (b.Boundary × b.Extra) ≃
    (Pattern s.sites × Pattern t.sites) × s.Fixed × t.Fixed :=
  (b.exterior.trans (s.divide.prodCongr t.divide)).trans (Equiv.prodProdProdComm _ _ _ _)

theorem separatePatch_read (x y : PlaneSite → Bool) :
    b.separatePatch s t (((b.chart ν).e.symm (readPattern b.volume x, readPattern b.volume y)).1) =
      ((readPattern s.sites x, readPattern t.sites y),
        readPattern ((b.volume \ p.first) \ s.sites) x,
        readPattern ((b.volume \ p.second) \ t.sites) y) := by
  rw [separatePatch, Equiv.trans_apply, Equiv.trans_apply, exterior_read]
  rfl

def patchProb (d : s.Fixed × t.Fixed) (i : Pattern s.sites × Pattern t.sites) :=
  s.prob ν d.1 i.1 * t.prob ν d.2 i.2

theorem patchProb_pos (d : s.Fixed × t.Fixed) (i : Pattern s.sites × Pattern t.sites) :
    0 < b.patchProb s t ν d i := mul_pos (s.prob_pos _ _ _) (t.prob_pos _ _ _)

theorem sum_patchProb (d : s.Fixed × t.Fixed) : ∑ i, b.patchProb s t ν d i = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [patchProb, ← Finset.mul_sum, Patch.sum_prob, mul_one]

/-- The genuine finite update with the critical local reference law. -/
def resample : Generator (b.Boundary × b.Extra) :=
  Update.conditional (b.separatePatch s t) (b.patchProb s t ν)

theorem resample_entry (w z : b.Boundary × b.Extra) :
    (b.resample s t ν).matrix w z =
      let e := b.separatePatch s t
      let g := Update.root e (b.patchProb s t ν)
      if (e z).2 = (e w).2 then g w * g z else 0 :=
  Update.matrix_apply _ _ (fun d i => (b.patchProb_pos s t ν d i).le) (b.sum_patchProb s t ν) w z

end Buffer

end UniqueCFT.StripWindow
end

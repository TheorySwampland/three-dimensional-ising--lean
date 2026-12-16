module

public import UniqueCFT.Lattice.Strip.Window.Keep.Definition
public import UniqueCFT.Lattice.Strip.Window.Keep.Permutation
public import UniqueCFT.Lattice.Strip.Window.Record

/-!
# Matrix entries in physical spin coordinates

The newly admitted letters are part of the old exterior. Kronecker
multiplication by the identity imposes exactly their old equality
condition, independently for each of the two copies.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Keep

open Entropy Entropy.Mutual Entropy.Kosaki QFTModel.Ising3D
open scoped Kronecker

variable {p q : Pair} (b : Buffer q) (ha : p.first ⊆ q.first) (hb : p.second ⊆ q.second)
    (ν : CriticalState)

/-- At fixed volume, return the surplus of the enlarged regions to the exterior. -/
def smaller : Buffer p := Buffer.between ha hb b.volume b.contain

abbrev Outside {q : Pair} (b : Buffer q) := b.Boundary × b.Extra

abbrev Coordinates {q : Pair} (b : Buffer q) := Outside b × Index q

abbrev Samples (V : Finset PlaneSite) := Pattern V × Pattern V

def permute : Coordinates (smaller b ha hb) ≃ Coordinates b :=
  ((smaller b ha hb).chart ν).e.trans (b.chart ν).e.symm

private theorem read_complement {A B V : Finset PlaneSite} (h : A ⊆ B) (hV : B ⊆ V)
    (x y : PlaneSite → Bool) :
    readPattern (V \ A) x = readPattern (V \ A) y ↔
      readPattern (V \ B) x = readPattern (V \ B) y ∧
      readPattern (B \ A) x = readPattern (B \ A) y := by
  have hd : Disjoint (V \ B) (B \ A) := disjoint_sdiff_self_left.mono_right Finset.sdiff_subset
  have he : (V \ B) ∪ (B \ A) = V \ A := by ext i; grind
  rw [← (split hd he).injective.eq_iff]
  exact Prod.mk.injEq _ _ _ _ |>.to_iff

theorem lift_read (X : Table p) (x y x' y' : PlaneSite → Bool) :
    lift ha hb X (readPattern q.first x, readPattern q.second y)
      (readPattern q.first x', readPattern q.second y') =
    if readPattern (q.first \ p.first) x = readPattern (q.first \ p.first) x' ∧
       readPattern (q.second \ p.second) y = readPattern (q.second \ p.second) y' then
      X (readPattern p.first x, readPattern p.second y)
        (readPattern p.first x', readPattern p.second y') else 0 := by
  have he (x y : PlaneSite → Bool) :
      regroup (subsetSplit ha) (subsetSplit hb) (readPattern q.first x, readPattern q.second y) =
        ((readPattern p.first x,readPattern p.second y),
          readPattern (q.first \ p.first) x,readPattern (q.second \ p.second) y) := rfl
  simp only [lift, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, he,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, mul_ite, mul_one, mul_zero]

set_option synthInstance.maxSize 1024

def physicalEntry (X : Table q) (z z' : Samples b.volume) : ℝ :=
  entry X ((b.chart ν).e.symm z) ((b.chart ν).e.symm z')

theorem physicalEntry_read (X : Table q) (x y x' y' : PlaneSite → Bool) :
    physicalEntry b ν X (readPattern b.volume x,readPattern b.volume y)
      (readPattern b.volume x',readPattern b.volume y') =
    if readPattern (b.volume \ q.first) x = readPattern (b.volume \ q.first) x' ∧
       readPattern (b.volume \ q.second) y = readPattern (b.volume \ q.second) y' then
      X (readPattern q.first x,readPattern q.second y)
        (readPattern q.first x',readPattern q.second y') else 0 := by
  simp only [physicalEntry, entry, ← b.exterior.injective.eq_iff, b.exterior_read,
    b.windows_read, Prod.mk.injEq]

private theorem split_entry (a b c d : Prop) [Decidable a] [Decidable b] [Decidable c]
    [Decidable d] (x : ℝ) :
    (if (a ∧ c) ∧ b ∧ d then x else 0) =
      if a ∧ b then (if c ∧ d then x else 0) else 0 := by
  split_ifs <;> tauto

theorem physicalEntry_lift_read (X : Table p) (x y x' y' : PlaneSite → Bool) :
    physicalEntry (smaller b ha hb) ν X (readPattern b.volume x,readPattern b.volume y)
      (readPattern b.volume x',readPattern b.volume y') =
    physicalEntry b ν (lift ha hb X) (readPattern b.volume x,readPattern b.volume y)
      (readPattern b.volume x',readPattern b.volume y') := by
  have hs := physicalEntry_read (smaller b ha hb) ν X x y x' y'
  refine hs.trans (Eq.trans ?_ (physicalEntry_read b ν (lift ha hb X) x y x' y').symm)
  rw [lift_read]
  dsimp only [smaller, Buffer.between]
  have hl := (Finset.union_subset_iff.mp b.contain).1
  have hr := (Finset.union_subset_iff.mp b.contain).2
  simp only [read_complement ha hl, read_complement hb hr]
  exact split_entry _ _ _ _ _

end UniqueCFT.StripWindow.Keep
end

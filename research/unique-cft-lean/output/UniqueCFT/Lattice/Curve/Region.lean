module

public import UniqueCFT.Entropy.Curve.Gate
public import UniqueCFT.Lattice.Narrow.Union

/-! The geometric information used to discard boundary conventions.
Only the local records and each individual group must be bounded. A
channel in the complementary region may itself be unbounded. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.Gate

open Narrow Set Bornology

structure Regions (g : Gate) : Prop where
  base : ∀ k < g.count, CurveCover (frontier (g.base k)) ∧ IsBounded (g.base k)
  piece : ∀ i, ∀ k < g.count, CurveCover (frontier (g.piece i k)) ∧ IsBounded (g.piece i k)
  hole : CurveCover (frontier g.hole)
  wing : ∀ i, CurveCover (frontier (g.wing i))
  keep : ∀ i, CurveCover (frontier (g.keep i)) ∧ IsBounded (g.keep i)
  guard : ∀ i, CurveCover (frontier (g.guard i)) ∧ IsBounded (g.guard i)
  cut : ∀ i, CurveCover (frontier (g.cut i)) ∧ IsBounded (g.cut i)

variable (g : Gate)

def edges (i : Bool) :=
  frontier (g.wing i) ∪ frontier (g.keep i) ∪ frontier (g.guard i) ∪ frontier (g.cut i) ∪
    collect (fun k => frontier (g.piece i k)) g.count

def boundary :=
  g.seam ∪ frontier g.hole ∪ collect (fun k => frontier (g.base k)) g.count ∪
    (g.edges false ∪ g.edges true)

def inner : Gate where
  count := g.count
  base k := interior (g.base k)
  piece i k := interior (g.piece i k)
  hole := interior g.hole
  wing i := interior (g.wing i)
  keep i := interior (g.keep i)
  guard i := interior (g.guard i)
  cut i := interior (g.cut i)
  seam := g.boundary
  δ := g.δ
  R := g.R
  positive := g.positive
  radius := g.radius

variable {g}

theorem curve_collect {A : ℕ → Set ℂ} {n : ℕ} (ha : ∀ k < n, CurveCover (A k)) :
    CurveCover (collect A n) := by
  simpa only [Finset.mem_range,collect] using
    CurveCover.biUnion (Finset.range n) (f := A) (fun k hk => ha k (Finset.mem_range.mp hk))

theorem Regions.edges (h : g.Regions) (i : Bool) : CurveCover (g.edges i) :=
  ((((h.wing i).union (h.keep i).1).union (h.guard i).1).union (h.cut i).1).union
    (curve_collect fun k hk => (h.piece i k hk).1)

theorem Regions.boundary (h : g.Regions) (hs : CurveCover g.seam) : CurveCover g.boundary :=
  ((hs.union h.hole).union (curve_collect fun k hk => (h.base k hk).1)).union
    ((h.edges false).union (h.edges true))

theorem Regions.inner (h : g.Regions) : g.inner.Regions where
  base k hk := ⟨(h.base k hk).1.mono frontier_interior_subset,
    (h.base k hk).2.subset interior_subset⟩
  piece i k hk := ⟨(h.piece i k hk).1.mono frontier_interior_subset,
    (h.piece i k hk).2.subset interior_subset⟩
  hole := h.hole.mono frontier_interior_subset
  wing i := (h.wing i).mono frontier_interior_subset
  keep i := ⟨(h.keep i).1.mono frontier_interior_subset,(h.keep i).2.subset interior_subset⟩
  guard i := ⟨(h.guard i).1.mono frontier_interior_subset,(h.guard i).2.subset interior_subset⟩
  cut i := ⟨(h.cut i).1.mono frontier_interior_subset,(h.cut i).2.subset interior_subset⟩

end UniqueCFT.Entropy.Sweep.Curve.Gate
end

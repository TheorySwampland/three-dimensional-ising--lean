module

public import UniqueCFT.Lattice.Strip.Window.Patch
public import UniqueCFT.Lattice.Strip.Window.Sector
public import UniqueCFT.Lattice.Mixing.Test

/-! Identification of retained labels with ordinary spin restrictions.
The exterior split followed by the patch split agrees with restricting
each sample directly to the patch and its complement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D Mixing

namespace Patch

variable {U V : Finset PlaneSite} (s : Patch (U \ V))

theorem subset_volume : s.sites ⊆ U := s.inside.trans Finset.sdiff_subset

theorem fixed_disjoint : Disjoint ((U \ V) \ s.sites) V := by
  rw [Finset.disjoint_left]
  grind

theorem fixed_union (h : V ⊆ U) : ((U \ V) \ s.sites) ∪ V = U \ s.sites := by
  have hs := s.inside
  ext i
  grind

def kept (h : V ⊆ U) : (s.Fixed × Pattern V) ≃ Pattern (U \ s.sites) :=
  (split s.fixed_disjoint (s.fixed_union h)).symm

theorem kept_read (h : V ⊆ U) (x : PlaneSite → Bool) :
    s.kept h (readPattern ((U \ V) \ s.sites) x, readPattern V x) =
      readPattern (U \ s.sites) x := (s.kept h).apply_symm_apply (readPattern (U \ s.sites) x)

end Patch

namespace Buffer

set_option synthInstance.maxSize 512

variable {p : Pair} (b : Buffer p) (s : Patch (b.volume \ p.first))
    (t : Patch (b.volume \ p.second)) (ν : CriticalState)

def kept : ((s.Fixed × t.Fixed) × Pattern p.first × Pattern p.second) ≃
    Pattern (b.volume \ s.sites) × Pattern (b.volume \ t.sites) :=
  (Equiv.prodProdProdComm _ _ _ _).trans
    ((s.kept (Finset.subset_union_left.trans b.contain)).prodCongr
      (t.kept (Finset.subset_union_right.trans b.contain)))

theorem kept_read (x y : PlaneSite → Bool) :
    b.kept s t (Update.retained (b.separatePatch s t) (b.chart ν)
      (readPattern b.volume x) (readPattern b.volume y)) =
      (readPattern (b.volume \ s.sites) x, readPattern (b.volume \ t.sites) y) := by
  simp only [Update.retained, separatePatch_read, windows_read, kept, Equiv.trans_apply,
    Equiv.prodProdProdComm, Equiv.coe_fn_mk, Equiv.prodCongr_apply, Prod.map, Patch.kept_read]

def patchBlock := Update.block (b.separatePatch s t) (b.chart ν)

theorem patchBlock_read (x y : PlaneSite → Bool) :
    (b.patchBlock s t ν).symm (readPattern b.volume x, readPattern b.volume y) =
      ((b.kept s t).symm (readPattern (b.volume \ s.sites) x,
        readPattern (b.volume \ t.sites) y), readPattern s.sites x, readPattern t.sites y) := by
  apply Prod.ext
  · exact (b.kept s t).eq_symm_apply.mpr (b.kept_read s t ν x y)
  · exact congrArg Prod.fst (b.separatePatch_read s t ν x y)

private theorem extend_read {U : Finset PlaneSite} (x : Pattern U) :
    readPattern U (extendSpin U x) = x := by
  funext i
  simp [readPattern, extendSpin, i.property]

theorem patchBlock_split (d : (s.Fixed × t.Fixed) × Pattern p.first × Pattern p.second)
    (i : Pattern s.sites × Pattern t.sites) :
    let z := b.patchBlock s t ν (d, i)
    (Mutual.subsetSplit s.subset_volume z.1, Mutual.subsetSplit t.subset_volume z.2) =
      ((i.1, (b.kept s t d).1), (i.2, (b.kept s t d).2)) := by
  let z := b.patchBlock s t ν (d, i)
  let x := extendSpin b.volume z.1
  let y := extendSpin b.volume z.2
  have h := b.patchBlock_read s t ν x y
  have hx : readPattern b.volume x = z.1 := extend_read _
  have hy : readPattern b.volume y = z.2 := extend_read _
  rw [hx, hy, Prod.mk.eta, show z = b.patchBlock s t ν (d, i) from rfl,
    Equiv.symm_apply_apply] at h
  have hd := congrArg (fun a => b.kept s t a.1) h
  have hi : i = (readPattern s.sites x, readPattern t.sites y) := congrArg Prod.snd h
  simp only [Equiv.apply_symm_apply] at hd
  change (Mutual.subsetSplit s.subset_volume z.1, Mutual.subsetSplit t.subset_volume z.2) = _
  rw [← hx, ← hy, hd, hi]
  rfl

end Buffer

end UniqueCFT.StripWindow
end

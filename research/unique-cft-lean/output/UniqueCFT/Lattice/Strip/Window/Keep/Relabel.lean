module

public import UniqueCFT.Lattice.Strip.Window.Keep.Coordinates
public import UniqueCFT.Lattice.Strip.Window.Keep.Comparison
public import UniqueCFT.Lattice.Strip.Window.PatchFactor

/-! The enlarged and original two-copy representations have the same
full records and differ only in the order of the coordinates. The
unitary regrouping preserves every vacuum-normalized reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Keep

open Entropy Entropy.Kosaki Fiber QFTModel.Ising3D Mixing

set_option synthInstance.maxSize 1024

variable {p q : Pair} (b : Buffer q) (ha : p.first ⊆ q.first) (hb : p.second ⊆ q.second)
    (ν : CriticalState)

private theorem read_surjective {V : Finset PlaneSite} (z : Pattern V) :
    ∃ x : PlaneSite → Bool, readPattern V x = z := by
  refine ⟨extendSpin V z,?_⟩
  funext i
  simp [readPattern, extendSpin, i.property]

theorem physicalEntry_lift (X : Table p) (z z' : Samples b.volume) :
    physicalEntry (smaller b ha hb) ν X z z' = physicalEntry b ν (lift ha hb X) z z' := by
  rcases z with ⟨i,j⟩
  rcases z' with ⟨k,l⟩
  obtain ⟨x,rfl⟩ := read_surjective i
  obtain ⟨y,rfl⟩ := read_surjective j
  obtain ⟨x',rfl⟩ := read_surjective k
  obtain ⟨y',rfl⟩ := read_surjective l
  exact physicalEntry_lift_read b ha hb ν X x y x' y'

theorem permute_entry (X : Table p) (z z' : Coordinates (smaller b ha hb)) :
    entry X z z' = entry (lift ha hb X) (permute b ha hb ν z) (permute b ha hb ν z') := by
  let e := ((smaller b ha hb).chart ν).e
  have h := physicalEntry_lift b ha hb ν X (e z) (e z')
  simp only [physicalEntry, e, Equiv.symm_apply_apply] at h
  exact h

def relabel :
    FiberSpace (Outside (smaller b ha hb)) (Index p) ≃ₗᵢ[ℝ] FiberSpace (Outside b) (Index q) :=
  changeIndex (permute b ha hb ν)

theorem relabel_act (X : Table p) (u : FiberSpace (Outside (smaller b ha hb)) (Index p)) :
    relabel b ha hb ν (act (Outside (smaller b ha hb)) X u) =
      act (Outside b) (lift ha hb X) (relabel b ha hb ν u) :=
  changeIndex_act (permute b ha hb ν) X (lift ha hb X) (permute_entry b ha hb ν X) u

theorem relabel_read (u : FiberSpace (Outside (smaller b ha hb)) (Index p)) :
    (b.chart ν).read (relabel b ha hb ν u) = ((smaller b ha hb).chart ν).read u :=
  read_reindex ((smaller b ha hb).chart ν) (b.chart ν)
    ((smaller b ha hb).vacuum_pos ν) (b.vacuum_pos ν) u

end UniqueCFT.StripWindow.Keep
end

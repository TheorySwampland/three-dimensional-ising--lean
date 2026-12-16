module

public import UniqueCFT.Lattice.Strip.Window.Model

/-! The exterior part of the two-copy vacuum chart is exactly the first
configuration off the first window and the second configuration off
the second window. In particular a local spin update can be placed in
the exterior without imposing any restriction on the buffer partition. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D

namespace Buffer

variable {p : Pair} (b : Buffer p)

theorem disjoint_left : Disjoint p.second (b.volume \ (p.first ∪ p.second)) := by
  rw [Finset.disjoint_left]
  grind

theorem disjoint_right : Disjoint p.first (b.volume \ (p.first ∪ p.second)) := by
  rw [Finset.disjoint_left]
  grind

theorem union_left :
    p.second ∪ (b.volume \ (p.first ∪ p.second)) = b.volume \ p.first := by
  have hc := b.contain
  have hd := p.disjoint
  ext i
  grind [Finset.disjoint_left]

theorem union_right :
    p.first ∪ (b.volume \ (p.first ∪ p.second)) = b.volume \ p.second := by
  have hc := b.contain
  have hd := p.disjoint
  ext i
  grind [Finset.disjoint_left]

/-- The first copy retains its unused second window, the second copy
retains its unused first window. Both also retain their full buffers. -/
def exterior : (b.Boundary × b.Extra) ≃
    Pattern (b.volume \ p.first) × Pattern (b.volume \ p.second) :=
  Fiber.doubleEquiv.trans (Equiv.prodCongr
    ((Equiv.prodCongr (Equiv.refl _) b.records.symm).trans
      (split b.disjoint_left b.union_left).symm)
    ((Equiv.prodCongr (Equiv.refl _) b.records.symm).trans
      (split b.disjoint_right b.union_right).symm))

theorem exterior_read (ν : CriticalState) (x y : PlaneSite → Bool) :
    b.exterior (((b.chart ν).e.symm (readPattern b.volume x, readPattern b.volume y)).1) =
      (readPattern (b.volume \ p.first) x, readPattern (b.volume \ p.second) y) := by
  apply b.exterior.eq_symm_apply.mp
  rfl

theorem windows_read (ν : CriticalState) (x y : PlaneSite → Bool) :
    ((b.chart ν).e.symm (readPattern b.volume x, readPattern b.volume y)).2 =
      (readPattern p.first x, readPattern p.second y) := rfl

end Buffer

end UniqueCFT.StripWindow
end

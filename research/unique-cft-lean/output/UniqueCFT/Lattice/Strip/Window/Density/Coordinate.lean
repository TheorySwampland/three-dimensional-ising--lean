module

public import UniqueCFT.Lattice.Strip.Window.Density.Error

/-! Buffered products evaluated on one or two samples. Both evaluations
use the same function of the core and the adjoining boundary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D Transfer Likelihood

namespace Buffer

set_option synthInstance.maxSize 512

variable {p : Pair} (b : Buffer p)

def joinLeft (e : Pattern b.first) (z : Pattern p.first) : Pattern b.left :=
  (split b.disjoint_first rfl).symm (z, e)

def joinRight (e : Pattern b.second) (z : Pattern p.second) : Pattern b.right :=
  (split b.disjoint_second rfl).symm (z, e)

theorem joinLeft_read (x : PlaneSite → Bool) :
    b.joinLeft (readPattern b.first x) (readPattern p.first x) = readPattern b.left x :=
  (split b.disjoint_first rfl).symm_apply_apply (readPattern b.left x)

theorem joinRight_read (x : PlaneSite → Bool) :
    b.joinRight (readPattern b.second x) (readPattern p.second x) = readPattern b.right x :=
  (split b.disjoint_second rfl).symm_apply_apply (readPattern b.right x)

def product (c : ℝ) (L : Pattern b.left → ℝ) (R : Pattern b.right → ℝ)
    (w : b.Boundary) (z : Pattern p.first × Pattern p.second) :=
  (c * L (b.joinLeft w.1 z.1)) * R (b.joinRight w.2 z.2)

theorem product_read (c : ℝ) (L : Pattern b.left → ℝ) (R : Pattern b.right → ℝ)
    (x y : PlaneSite → Bool) :
    b.product c L R (readPattern b.first x, readPattern b.second y)
      (readPattern p.first x, readPattern p.second y) =
      (c * L (readPattern b.left x)) * R (readPattern b.right y) := by
  simp only [product, joinLeft_read, joinRight_read]

def full (F : b.Boundary × b.Rest → Pattern p.first × Pattern p.second → ℝ)
    (z : Pattern b.volume) := F (b.coord z).1 (b.coord z).2

theorem full_read (F : b.Boundary × b.Rest → Pattern p.first × Pattern p.second → ℝ)
    (x : PlaneSite → Bool) :
    b.full F (readPattern b.volume x) = F (b.label x) (core p x) := rfl

end Buffer


end UniqueCFT.StripWindow
end

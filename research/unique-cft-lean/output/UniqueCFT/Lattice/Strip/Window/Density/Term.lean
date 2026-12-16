module

public import UniqueCFT.Lattice.Strip.Window.Density.Reading
public import UniqueCFT.Lattice.Strip.Window.Density.Coordinate
import Mathlib.Tactic.Ring

/-! A single separated summand in the common Gram approximation.
Its coefficient is placed on the first local factor, leaving every
auxiliary reading bounded by one. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D Likelihood Coupling

namespace Density

set_option synthInstance.maxSize 512

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ) (u v : Planar.Patch)
    (hd : Disjoint (closure u.window) (closure v.window))
    {V : ℕ → Finset PlaneSite} (hv : ∀ n, u.windowSites r.limit.1 n ∪ v.windowSites r.limit.1 n ⊆ V n)
    (hV : Germ.Exhausts a V)

open UniqueCFT.Transfer (germSpace bulkMap)
open Fiber

structure Term where
  cell : Cell u v
  c : ℝ
  l : Reading r (Left r u v hd hv) cell.l
  rgt : Reading r (Right r u v hd hv) cell.r
  h : Reading r (Rest r u v hd hv) cell.h

include hV in
theorem exists_term (z : Cell u v) (c : ℝ) :
    ∃ t : Term r u v hd hv, t.cell = z ∧ t.c = c := by
  obtain ⟨l⟩ := exists_reading r (left_limit r u v hd hv) z.ml
  obtain ⟨w⟩ := exists_reading r (right_limit r u v hd hv) z.mr
  obtain ⟨h⟩ := exists_reading r (rest_limit r u v hd hv hV) z.mh
  exact ⟨⟨z, c, l, w, h⟩, rfl, rfl⟩

variable {r u v hd hv} {m : ℕ}

namespace Term

variable (t : Term r u v hd hv)

def vector := t.c • Triple.vector μ.toMeasure (cell_le u v) t.cell

def localFactor (n : ℕ) :=
  (buffers r u v hd hv n).product t.c (t.l.finite n) (t.rgt.finite n)

def fullFactor (n : ℕ) (w : (buffers r u v hd hv n).Boundary × (buffers r u v hd hv n).Rest)
    (z : Pattern (u.coreSites r.limit.1 n) × Pattern (v.coreSites r.limit.1 n)) :=
  t.h.finite n w.2 * t.localFactor n w.1 z

def measurement (n : ℕ) :=
  Single.observe r n (V n) ((buffers r u v hd hv n).full (t.fullFactor n))

theorem observed (n : ℕ) :
    t.measurement n =ᵐ[law μ] fun ω =>
      t.h.eval n ω * ((t.c * t.l.eval n ω) * t.rgt.eval n ω) := by
  refine (Single.observe_ae r n _ _).trans (.of_forall fun ω => ?_)
  exact congrArg (t.h.eval n ω * ·) ((buffers r u v hd hv n).product_read
    t.c (t.l.finite n) (t.rgt.finite n) (sample r n ω) (sample r n ω))

theorem strong : Tendsto t.measurement atTop (𝓝 (bulkMap μ t.vector)) := by
  let s := t.h.scalar.mul (((Scalar.const μ t.c).mul t.l.scalar).mul t.rgt.scalar)
  have he : s.vector = t.vector := by
    apply Lp.ext
    refine s.vector_ae.trans ?_
    let w := Triple.vector μ.toMeasure (cell_le u v) t.cell
    have he : w =ᵐ[μ.toMeasure] bit t.cell.event := indicatorConstLp_coeFn
    filter_upwards [he, Lp.coeFn_smul t.c w] with x hx h'
    change bit t.cell.h x * ((t.c * bit t.cell.l x) * bit t.cell.r x) = (t.c • w : Lp ℝ 2 _) x
    rw [h', Pi.smul_apply, smul_eq_mul, hx]
    by_cases hh : x ∈ t.cell.h <;> by_cases hl : x ∈ t.cell.l <;> by_cases hr : x ∈ t.cell.r <;>
      simp [bit, Triple.event, hh, hl, hr]
  rw [← he]
  exact s.strong t.observed

end Term

end Density


end UniqueCFT.StripWindow
end

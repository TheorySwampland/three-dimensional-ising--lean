module

public import UniqueCFT.Lattice.Strip.Window.Density.Product
import Mathlib.Tactic.Ring

/-! Both Gram vectors of a separated factor on the independent copies.
The correction is the product of two one-copy multipliers and is the
same in the left and right vectors. -/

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


abbrev apparatus := Germ.actual r (buffers r u v hd hv) hV

def root (V : ℕ → Finset PlaneSite) (n : ℕ) (z : Coupling.Space) :=
  Real.sqrt ((ratio (planeLaw ν) (u.coreSites r.limit.1 n) (u.ringSites r.limit.1 n)
    (u.outerSites r.limit.1 V n) (sample r n z))⁻¹)

include hV in
theorem exists_root : Nonempty (Scalar μ (root r u V)) := by
  obtain ⟨q⟩ := u.field_ratio r hV
  exact ⟨Scalar.root (r := r) q⟩

namespace Term

variable {r u v hd hv} (t : Term r u v hd hv)

def sideL (n : ℕ) (ω : Coupling.Space) := root r u V n ω * (t.c * t.l.eval n ω)
def sideR (n : ℕ) (ω : Coupling.Space) := root r v V n ω * t.rgt.eval n ω

include hV in
theorem multipliers :
    Nonempty (Scalar μ t.sideL) ∧ Nonempty (Scalar μ t.sideR) := by
  obtain ⟨f⟩ := exists_root r u hV
  obtain ⟨g⟩ := exists_root r v hV
  exact ⟨⟨f.mul ((Scalar.const μ t.c).mul t.l.scalar)⟩, ⟨g.mul t.rgt.scalar⟩⟩

theorem observable (n : ℕ) (z : Coupling.Space × Coupling.Space) :
    let L := (apparatus r u v hd hv hV).coupled
    L.observable n (t.localFactor n) ((L.draw n).left z) ((L.draw n).right z) =
      t.sideL n z.1 * t.sideR n z.2 := by
  let b := buffers r u v hd hv n
  let x := sample r n z.1
  let y := sample r n z.2
  let w := (b.chart ν).e.symm (readPattern b.volume x, readPattern b.volume y)
  change (b.model ν).correction w.1 w.2 * t.localFactor n w.1.1 w.2 = _
  have hc := b.correction_on_copies ν x y
  have hl : b.left = u.windowSites r.limit.1 n := Buffer.patches_left _ _ _ _ _ _ _
  have hr : b.right = v.windowSites r.limit.1 n := Buffer.patches_right _ _ _ _ _ _ _
  rw [hl, hr] at hc
  have hh : (b.model ν).correction w.1 w.2 = root r u V n z.1 * root r v V n z.2 := hc
  have he : t.localFactor n w.1.1 w.2 = t.c * t.l.eval n z.1 * t.rgt.eval n z.2 :=
    b.product_read t.c _ _ x y
  rw [hh, he, sideL, sideR]
  ring

theorem left :
    let L := (apparatus r u v hd hv hV).coupled
    ∃ y : Germ.Plane μ, Tendsto
      (fun n => (L.draw n).lift (L.observable n (t.localFactor n))) atTop
        (𝓝 (injection μ y)) := by
  obtain ⟨⟨f⟩, ⟨g⟩⟩ := t.multipliers hV
  let L := apparatus r u v hd hv hV
  refine f.product g (tendsto_const_nhds (x := injection μ L.vacuum)) ?_
  intro n
  filter_upwards [(L.coupled.draw n).lift_ae (L.coupled.observable n (t.localFactor n)),
    L.unit] with z hz hz'
  rw [hz]
  change (injection μ L.vacuum) z = 1 at hz'
  rw [hz', mul_one]
  exact t.observable hV n z

end Term

end Density


end UniqueCFT.StripWindow
end

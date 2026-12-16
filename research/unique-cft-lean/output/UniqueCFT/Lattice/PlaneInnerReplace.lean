module

public import UniqueCFT.Lattice.PlaneInnerPatch

/-! Replacing an interior pair of patches and replacing the same patches
in the switched exterior give identical samples, coefficients and vacuum
amplitudes. The comparison is pointwise in the two original spin fields. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Kosaki QFTModel.Ising3D

namespace Update

variable {A B W U I R : Type*} [Fintype A] [Fintype B]
    {T : A → B → ℝ} {v : FiberSpace W U} (C : VacuumChart T v)

theorem chartReplace_eq_iff (e : W ≃ I × R) (a b : A × B) (i : I) :
    chartReplace C e a i = b ↔
      ((e (C.e.symm b).1).1 = i ∧ (e (C.e.symm b).1).2 = (e (C.e.symm a).1).2) ∧
        (C.e.symm b).2 = (C.e.symm a).2 := by
  rw [chartReplace, ← Equiv.eq_symm_apply, eq_comm, Prod.mk.injEq]
  rw [replace, Equiv.eq_symm_apply, Prod.mk.injEq]

theorem transposeChart_symm (a : A × B) :
    (transposeChart C).e.symm a = ((C.e.symm a).2, (C.e.symm a).1) := rfl

end Update

namespace Buffer

open Update

set_option synthInstance.maxSize 1024

variable {p : Pair} (b : Buffer p) (ν : CriticalState)
    (s : Patch p.first) (t : Patch p.second) (x y : PlaneSite → Bool)
    (i : Pattern s.sites × Pattern t.sites)

theorem innerReplace_read :
    chartReplace (transposeChart (b.chart ν)) (Pair.innerSplit s t)
      (readPattern b.volume x, readPattern b.volume y) i =
      (readPattern b.volume (s.writePlane x i.1), readPattern b.volume (t.writePlane y i.2)) := by
  rw [chartReplace_eq_iff]
  simp only [transposeChart_symm, windows_read, Pair.innerSplit_read,
    Patch.read_writePlane_sites, Patch.read_writePlane_rest, Prod.mk.eta, true_and]
  apply b.exterior.injective
  rw [exterior_read, exterior_read,
    s.read_writePlane_disjoint (disjoint_sdiff_self_left.mono_right s.inside),
    t.read_writePlane_disjoint (disjoint_sdiff_self_left.mono_right t.inside)]

theorem flippedReplace_read :
    chartReplace (b.flip.chart ν)
      (b.flip.separatePatch (s.enlarge b.inner_left) (t.enlarge b.inner_right))
      (readPattern b.volume x, readPattern b.volume y) i =
      (readPattern b.volume (s.writePlane x i.1), readPattern b.volume (t.writePlane y i.2)) := by
  rw [chartReplace_eq_iff]
  rw [b.flip.separatePatch_read, b.flip.separatePatch_read, b.flip.windows_read, b.flip.windows_read]
  simp only [Patch.enlarge, Pair.flip, flip, Patch.read_writePlane_sites, Patch.read_writePlane_rest,
    s.read_writePlane_disjoint (p.disjoint.symm.mono_right s.inside),
    t.read_writePlane_disjoint (p.disjoint.mono_right t.inside), Prod.mk.eta, and_self]

theorem coefficient_flip :
    chartCoefficient (transposeChart (b.chart ν)) (Pair.innerSplit s t) (Pair.innerProb s t ν)
      (readPattern b.volume x, readPattern b.volume y) i =
      chartCoefficient (b.flip.chart ν)
        (b.flip.separatePatch (s.enlarge b.inner_left) (t.enlarge b.inner_right))
        (b.flip.patchProb (s.enlarge b.inner_left) (t.enlarge b.inner_right) ν)
        (readPattern b.volume x, readPattern b.volume y) i := by
  rw [chartCoefficient, chartCoefficient, coefficient, coefficient, transposeChart_symm]
  dsimp only
  rw [windows_read, Pair.innerSplit_read, b.flip.separatePatch_read]
  rfl

theorem amplitude_flip (z : Pattern b.volume × Pattern b.volume) :
    chartAmplitude (transposeChart (b.chart ν)) z = chartAmplitude (b.flip.chart ν) z := by
  apply (sq_eq_sq₀ (b.vacuum_pos ν _ _).le (b.flip.vacuum_pos ν _ _).le).mp
  exact (b.vacuum_mass ν z.1 z.2).trans (b.flip.vacuum_mass ν z.1 z.2).symm

end Buffer
end UniqueCFT.StripWindow
end

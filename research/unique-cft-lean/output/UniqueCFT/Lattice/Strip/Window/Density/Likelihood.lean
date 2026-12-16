module

public import UniqueCFT.Lattice.Strip.Window.Density.Patches
public import UniqueCFT.Lattice.Strip.Window.OddsKernel
import Mathlib.Tactic.Linarith

/-! All three factors in the physical density have positive bounded
limits on the same continuum plane record. The middle conditioning
step permits omitting the first core from the observed volume. -/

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

include hd in
theorem ring_ratio :
    Nonempty (FieldRatio (planeLaw ν) (law μ) globalGerm Prod.fst (sample r)
      (u.ringSites r.limit.1) (fun _ => ∅) (v.ringSites r.limit.1)) := by
  have hs := u.ring_regular r.limit.1
  have ht := v.ring_regular r.limit.1
  have he : RegularRecord a (fun _ => ∅) := by
    simpa only [sdiff_self, Finset.bot_eq_empty] using hs.sdiff hs
  have hsep : closure u.window ⊆ (closure v.window)ᶜ :=
    fun _ hu hv => Set.disjoint_left.mp hd hu hv
  obtain ⟨d, h, h'⟩ := u.bounded.isCompact_closure.exists_thickening_subset_open
    isClosed_closure.isOpen_compl hsep
  have hl : 0 < d / 4 := by linarith
  apply (hs.piece_tests he ht r hl (Narrow.Germ.cells u.bounded.closure hl)).field
    u.bounded.closure hl
  · refine .of_forall fun n i hi z hz => ?_
    have hd' : d ≤ dist (planarPoint (a n) i) z := by
      by_contra! hn
      exact h' (Metric.mem_thickening_iff.mpr ⟨z, hz, hn⟩)
        (subset_closure (((v.mem_ringSites r.limit.1 n i).mp hi).1))
    have hh := Narrow.Germ.dist_of_lift (planarPoint (a n) i) z
    rw [← lifted_planePoint, Narrow.Germ.lift_planePoint (x := planeEmbed i) _ rfl,
      lifted_planePoint] at hh
    linarith only [hh, hd']
  · exact .of_forall fun n i hi =>
      subset_closure (((u.mem_ringSites r.limit.1 n i).mp hi).1)

include hV in
theorem masked_ratio :
    Nonempty (v.Density r (fun n => V n \ u.coreSites r.limit.1 n)) := by
  obtain ⟨l, hl, hf⟩ := v.outer_far r.limit.1 (fun n => V n \ u.coreSites r.limit.1 n)
  have he : v.outerSites r.limit.1 (fun n => V n \ u.coreSites r.limit.1 n) =
      fun n => V n \ (u.coreSites r.limit.1 n ∪ v.windowSites r.limit.1 n) := by
    funext n
    ext i
    simp only [Planar.Patch.outerSites, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hh : PieceTests a l (Narrow.Germ.cells v.bounded_core.closure hl) (v.coreSites r.limit.1)
      (v.ringSites r.limit.1) (v.outerSites r.limit.1 (fun n => V n \ u.coreSites r.limit.1 n))
        (Traced r) := by
    rw [he]
    exact (v.core_regular _).piece_tests_exterior (v.ring_regular _)
      ((u.core_regular _).union (v.window_regular _)) hV r hl _
  exact hh.field v.bounded_core.closure hl (.of_forall hf) (v.core_near _)

end Density


end UniqueCFT.StripWindow
end

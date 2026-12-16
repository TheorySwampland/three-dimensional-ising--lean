module

public import UniqueCFT.Lattice.Strip.Window.Patch
public import UniqueCFT.Lattice.Strip.Window.Commutation

/-! Replacement of a spin patch leaves every disjoint restriction
unchanged. The support of the local reference probability is the
specified ring, even though the full retained record is available. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open QFTModel.Ising3D

namespace Patch

variable {U : Finset PlaneSite} (s t : Patch U)

def write (x : Pattern U) (i : Pattern s.sites) := Update.replace s.divide x i

theorem write_apply (x : Pattern U) (i : Pattern s.sites) (z : ↥U) :
    s.write x i z = if h : z.val ∈ s.sites then i ⟨z.val, h⟩ else x z := by
  simp only [write, Update.replace, divide, Mutual.subsetSplit, split,
    Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]

theorem write_elsewhere (x : Pattern U) (i : Pattern s.sites) {z : ↥U}
    (hz : z.val ∉ s.sites) : s.write x i z = x z := by
  rw [write_apply, dite_eq_right hz]

theorem write_commute (hd : Disjoint s.sites t.sites) (x : Pattern U)
    (i : Pattern s.sites) (j : Pattern t.sites) :
    t.write (s.write x i) j = s.write (t.write x j) i := by
  funext z
  by_cases hz : z.val ∈ s.sites
  · rw [t.write_elsewhere _ _ (Finset.disjoint_left.mp hd hz), s.write_apply, s.write_apply,
      dite_eq_left hz, dite_eq_left hz]
  · rw [s.write_elsewhere _ _ hz, t.write_apply, t.write_apply, s.write_elsewhere _ _ hz]

theorem written_restriction (hd : Disjoint s.sites t.sites)
    (x : Pattern U) (j : Pattern t.sites) :
    (s.divide (t.write x j)).1 = (s.divide x).1 := by
  funext z
  exact t.write_elsewhere x j (z := ⟨z.val, s.inside z.property⟩)
    (Finset.disjoint_left.mp hd z.property)

theorem written_reference (hd : Disjoint s.ring t.sites)
    (x : Pattern U) (j : Pattern t.sites) :
    s.reference (s.divide (t.write x j)).2 = s.reference (s.divide x).2 := by
  funext z
  exact t.write_elsewhere x j (z := ⟨z.val, (Finset.mem_sdiff.mp (s.outside z.property)).1⟩)
    (Finset.disjoint_left.mp hd z.property)

theorem written_prob (hd : Disjoint s.ring t.sites)
    (ν : CriticalState) (x : Pattern U) (j : Pattern t.sites) :
    s.prob ν (s.divide (t.write x j)).2 = s.prob ν (s.divide x).2 := by
  funext i
  rw [prob, written_reference _ _ hd]
  rfl

theorem stable (hd : Disjoint s.sites t.sites) (hr : Disjoint s.ring t.sites)
    (ν : CriticalState) : Update.Stable s.divide (s.prob ν) t.divide :=
  fun x j => ⟨s.written_restriction t hd x j, s.written_prob t hr ν x j⟩

theorem write_pattern {V : Finset PlaneSite} (h : V ⊆ U) (hd : Disjoint V s.sites)
    (x : Pattern U) (i : Pattern s.sites) :
    (Mutual.subsetSplit h (s.write x i)).1 = (Mutual.subsetSplit h x).1 := by
  funext z
  exact s.write_elsewhere x i (z := ⟨z.val, h z.property⟩)
    (Finset.disjoint_left.mp hd z.property)

end Patch

end UniqueCFT.StripWindow
end

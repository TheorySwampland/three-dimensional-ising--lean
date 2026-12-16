module

public import UniqueCFT.Lattice.Strip.Window.Kept
public import UniqueCFT.Lattice.Strip.Window.Correction
import Mathlib.Tactic.Ring

/-! The retained block mass is the product of the two ordinary
complement cylinder probabilities. This identification removes the
artificial buffer coordinates from the density correction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki Transfer QFTModel.Ising3D

namespace Buffer

set_option synthInstance.maxSize 512

variable {p : Pair} (b : Buffer p) (s : Patch (b.volume \ p.first))
    (t : Patch (b.volume \ p.second)) (ν : CriticalState)
    (d : (s.Fixed × t.Fixed) × Pattern p.first × Pattern p.second)
    (i : Pattern s.sites × Pattern t.sites)

theorem amplitude_sq :
    Update.amplitude (b.separatePatch s t) (b.model ν).vacuum d i ^ 2 =
      weight (planeLaw ν) (b.patchBlock s t ν (d, i)).1 *
      weight (planeLaw ν) (b.patchBlock s t ν (d, i)).2 := by
  have h := (b.chart ν).mass ((b.separatePatch s t).symm (i, d.1)) d.2
  rw [row_pair, col_pair] at h
  exact h.symm

theorem amplitude_pair :
    Update.amplitude (b.separatePatch s t) (b.model ν).vacuum d i ^ 2 =
      pair (planeLaw ν) _ _ i.1 (b.kept s t d).1 *
      pair (planeLaw ν) _ _ i.2 (b.kept s t d).2 := by
  have h := b.patchBlock_split s t ν d i
  let x := (b.patchBlock s t ν (d, i)).1
  let y := (b.patchBlock s t ν (d, i)).2
  have hx : x = (Mutual.subsetSplit s.subset_volume).symm (i.1, (b.kept s t d).1) :=
    (Mutual.subsetSplit _).eq_symm_apply.mpr (congrArg Prod.fst h)
  have hy : y = (Mutual.subsetSplit t.subset_volume).symm (i.2, (b.kept s t d).2) :=
    (Mutual.subsetSplit _).eq_symm_apply.mpr (congrArg Prod.snd h)
  rw [amplitude_sq]
  change weight (planeLaw ν) x * weight (planeLaw ν) y = _
  rw [hx, hy, Entropy.weight, Entropy.weight, Mutual.subsetSplit, Mutual.subsetSplit,
    cylinder_split_symm, cylinder_split_symm]
  rfl

theorem retained_mass :
    (∑ j, Update.amplitude (b.separatePatch s t) (b.model ν).vacuum d j ^ 2) =
      weight (planeLaw ν) (b.kept s t d).1 * weight (planeLaw ν) (b.kept s t d).2 := by
  rw [Fintype.sum_prod_type]
  simp only [amplitude_pair, ← Finset.mul_sum, ← Finset.sum_mul]
  exact congrArg₂ (· * ·) (col_pair _ _ _) (col_pair _ _ _)

theorem retained_mass_read (x y : PlaneSite → Bool) :
    let d' := Update.retained (b.separatePatch s t) (b.chart ν)
      (readPattern b.volume x) (readPattern b.volume y)
    (∑ j, Update.amplitude (b.separatePatch s t) (b.model ν).vacuum d' j ^ 2) =
      weight (planeLaw ν) (readPattern (b.volume \ s.sites) x) *
      weight (planeLaw ν) (readPattern (b.volume \ t.sites) y) := by
  dsimp only
  rw [retained_mass, kept_read]

end Buffer

end UniqueCFT.StripWindow
end

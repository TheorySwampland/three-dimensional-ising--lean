module

public import UniqueCFT.Entropy.Half.Guard
public import UniqueCFT.Lattice.Pinned.DiskProduct
public import UniqueCFT.Entropy.Pinned.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform disk budgets in all finite Gibbs boxes. Translating the
observation frame lets a single centered disk comparison pay for
every member of a planar cover. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Partition Entropy.Sweep Entropy.Half QFTModel.Ising3D

theorem PlaneDiskDomination.budget {C d : ℝ} (h : PlaneDiskDomination C d) (hd : 0 < d)
    (n : ℕ) (ω : Circle × ℂ) :
    DiskBudget (planeBox n) (Pinned.profile (planeBoxLaw n) (planeBox n)) (position ω)
      (2 * C) (max 1 d) := by
  intro c r hr P Q hP hQ hp hq
  have hrd : d ≤ r := (le_max_right _ _).trans hr
  have hpos := hd.trans_le hrd
  have hdis : Disjoint P Q := Finset.disjoint_left.mpr fun i hi hj => by
    linarith only [hpos,hp i hi,hq i hj]
  refine ⟨hdis, fun Z hz => ?_⟩
  have ha : P \ Z ⊆ planeBox n \ Z := Finset.sdiff_subset_sdiff_left Z hP
  have hb : Q \ Z ⊆ planeBox n \ Z := Finset.sdiff_subset_sdiff_left Z hQ
  let ω' := (ω.1, ω.2 - (rotation ω.1).symm c)
  have he (i : PlaneSite) : position ω' i = position ω i - c := by
    simp only [position, ω', ← add_sub_assoc, map_sub, LinearIsometryEquiv.apply_symm_apply]
  apply Pinned.info_le_of_branches (planeBoxLaw n) ha hb
  intro p _
  rw [← planePinnedLaw_eq hz]
  have hu := h.pinned ω' r r hpos hrd hz ha hb
    (hdis.mono Finset.sdiff_subset Finset.sdiff_subset)
    (fun i hi => by rw [he]; exact hp i (Finset.mem_sdiff.mp hi).1)
    (fun i hi => by rw [he, ← two_mul]; exact hq i (Finset.mem_sdiff.mp hi).1) p
  refine hu.trans_eq ?_
  rw [div_self hpos.ne']
  ring

end UniqueCFT
end

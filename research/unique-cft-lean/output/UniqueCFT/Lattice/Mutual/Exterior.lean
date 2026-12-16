module

public import UniqueCFT.Entropy.Mutual.ExteriorPure
public import UniqueCFT.Lattice.Pinned.Disk
public import UniqueCFT.Lattice.PlanePure

/-! Decoupling the exterior of any growing buffer from a fixed local
region on the critical Ising plane. The only uniform bound needed
comes from the disk shell estimate at a single, fixed diameter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Mutual.Remote QFTModel.Ising3D Filter Metric Set
open scoped Topology

theorem PlaneDiskDomination.buffer {C d : ℝ} (h : PlaneDiskDomination C d) (hd : 0 < d) :
    BufferBound atTop planeBoxLaw planeBox := by
  intro s
  let ω : Circle × ℂ := (1, 0)
  obtain ⟨K,hK⟩ := ((s.finite_toSet).image fun i => ‖position ω i‖).bddAbove
  let R := max K d
  have hR : 0 < R := hd.trans_le (le_max_right _ _)
  have hp (i : PlaneSite) (hi : i ∈ s) : ‖position ω i‖ ≤ R :=
    (hK ⟨i,hi,rfl⟩).trans (le_max_left _ _)
  refine ⟨Real.exp (C * (1 + R / d)), ?_⟩
  filter_upwards [eventually_ge_atTop (sites ω (ball 0 (R + d)))] with t ht
  filter_upwards [tendsto_planeBox.eventually (eventually_ge_atTop s)] with n hn
  have hq (i : PlaneSite) (hi : i ∈ planeBox n \ (s ∪ t)) : R + d ≤ ‖position ω i‖ := by
    by_contra! hlt
    apply (Finset.mem_sdiff.mp hi).2
    apply Finset.mem_union_right
    exact ht ((mem_sites isBounded_ball).mpr (mem_ball.mpr (by rwa [dist_zero_right])))
  have hz := Finset.empty_subset (planeBox n)
  have hd' : Disjoint s (planeBox n \ (s ∪ t)) :=
    disjoint_sdiff_self_right.mono_left Finset.subset_union_left
  have he := h n ω R d hR le_rfl hz (show s ⊆ planeBox n \ ∅ by simpa using hn)
    (show planeBox n \ (s ∪ t) ⊆ planeBox n \ ∅ by
      rw [Finset.sdiff_empty]
      exact Finset.sdiff_subset) hd' hp hq (fun _ => false)
  simpa only [planePinnedLaw_eq, pinned_empty, Finset.sdiff_empty] using he

/-- In particular, the entropy increment of a bounded condition agrees
with the negative increment for its full exterior. -/
theorem planeExteriorDecay (ν : CriticalState) : ExteriorDecay (planeEntropy ν) := by
  obtain ⟨C, d, _, hd, h⟩ := exists_planeDiskDomination ν
  refine (h.buffer hd).decay (planePure ν) tendsto_planeBox ?_ (tendsto_planeBoxEntropy ν)
  intro s x y
  exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_planeBoxDensity ν s) x) y)

end UniqueCFT
end

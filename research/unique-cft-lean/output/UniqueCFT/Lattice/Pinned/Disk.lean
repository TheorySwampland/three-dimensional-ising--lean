module

public import UniqueCFT.Lattice.Pinned.DiskProduct
public import UniqueCFT.Lattice.Pinned.Sweep
public import UniqueCFT.Entropy.SweepDisk

/-! The concentric disk estimate for the critical Ising plane.

At each fixed observation frame the finite exterior is taken up to the
box boundary. Its information has a limit involving only three bounded
regions. The uniform estimate therefore passes to the averaged disk
observable without averaging the individual finite-box thresholds. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Partition
open Entropy.Sweep Metric Filter QFTModel.Ising3D

variable {C d₀ : ℝ}

/-- The entire exterior in the limiting plane, read through finite-region
entropies in one observation frame. -/
theorem PlaneDiskDomination.sample (h : PlaneDiskDomination C d₀) (ν : CriticalState)
    (ω : Circle × ℂ) (R w : ℝ) (hR : 0 < R) (hw : 0 < w) (hd : d₀ ≤ w) :
    planeEntropy ν (sites ω (ball 0 R)) + planeEntropy ν (sites ω (ball 0 (R + w))) -
      planeEntropy ν (sites ω (ball 0 (R + w)) \ sites ω (ball 0 R)) ≤ C * (1 + R / w) := by
  let P := sites ω (ball 0 R)
  let K := sites ω (ball 0 (R + w))
  have ha := (window_ball 0 R).bounded
  have hk := (window_ball 0 (R + w)).bounded
  have hp : P ⊆ K := sites_mono hk (ball_subset_ball (le_add_of_nonneg_right hw.le)) ω
  refine planeEntropy_exterior_le ν hp ?_
  filter_upwards [tendsto_planeBox.eventually (eventually_ge_atTop P)] with n hn
  have hz := (Finset.empty_subset (planeBox n))
  have hP (i) (hi : i ∈ P) : ‖position ω i‖ ≤ R := by
    have hi' := mem_ball.mp ((mem_sites ha).mp hi)
    rw [dist_zero_right] at hi'
    exact hi'.le
  have hQ (i) (hi : i ∈ planeBox n \ K) : R + w ≤ ‖position ω i‖ := by
    by_contra! ht
    apply (Finset.mem_sdiff.mp hi).2
    exact (mem_sites hk).mpr (mem_ball.mpr (by rwa [dist_zero_right]))
  have hs := h.pinned ω R w hR hd hz (show P ⊆ planeBox n \ ∅ by simpa using hn)
    (show planeBox n \ K ⊆ planeBox n \ ∅ by simp)
    (disjoint_sdiff_self_right.mono_left hp) hP hQ (fun _ => false)
  simpa only [planePinnedLaw_eq, pinned_empty, Finset.sdiff_empty] using hs

theorem PlaneDiskDomination.exterior (h : PlaneDiskDomination C d₀) (ν : CriticalState) :
    DiskExterior (planeEntropy ν) C d₀ := by
  intro R w hR hw hd
  have ha := window_ball 0 R
  have hk := window_ball 0 (R + w)
  refine sweep_average_difference_le _ ha hk (hk.sdiff ha) fun ω => ?_
  rw [sites_sdiff hk.bounded ha.bounded]
  exact h.sample ν ω R w hR hw hd

/-- No separate geometric or entropy estimate is assumed. -/
theorem planeDiskExterior (ν : CriticalState) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ DiskExterior (planeEntropy ν) C d := by
  obtain ⟨C, d, hC, hd, h⟩ := exists_planeDiskDomination ν
  exact ⟨C, d, hC, hd, h.exterior ν⟩

end UniqueCFT
end

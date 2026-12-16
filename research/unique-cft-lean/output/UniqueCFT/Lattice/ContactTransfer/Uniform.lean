module

public import UniqueCFT.Entropy.Contact.Basis
public import UniqueCFT.Entropy.Inner.Probe
public import UniqueCFT.Lattice.PlaneMixedBound
public import UniqueCFT.Lattice.PlaneEntropy

/-! A compact left probe is separated from every right tube, uniformly
in its length. Apply product domination directly to these two records
in physical coordinates, before taking the sampling average. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.ContactTransfer

open Entropy Entropy.Sweep Entropy.Partition Filter MeasureTheory Metric Set
open QFTModel.Ising3D (CriticalState)
open scoped Topology

variable {P : Set ℂ} {r u v t D L : ℝ} {N s : ℕ → ℝ}

theorem separated_probe (hP : Window P) (hL : ∀ z ∈ P, ‖z‖ ≤ L)
    (hi : thickening D P ⊆ leftArm r u) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : 0 < t) (ω : Circle × ℂ) :
    PlaneSeparated (L+L) D t⁻¹ ω (sites ω (magnify t P)) (sites ω (tube (t*r) 0 v)) := by
  have hp (i : PlaneSite) (hi : i ∈ sites ω (magnify t P)) : t⁻¹ • position ω i ∈ P := by
    obtain ⟨z,hz,he⟩ := (mem_sites (hP.magnify ht).bounded).mp hi
    rwa [← he,inv_smul_smul₀ ht.ne']
  constructor
  · intro i hi j hj
    exact (dist_le_norm_add_norm _ _).trans (add_le_add (hL _ (hp _ hi)) (hL _ (hp _ hj)))
  · intro i hi' j hj
    apply le_of_not_gt
    intro h
    have hleft := hi (ball_subset_thickening (hp _ hi') D (mem_ball.mpr h))
    have hright : t⁻¹ • position ω j ∈ tube r 0 (t⁻¹*v) := by
      have hj' := (mem_sites (window_tube _ _ _).bounded).mp hj
      have he := (scale_tube (inv_pos.mpr ht)).mpr hj'
      rwa [inv_mul_cancel_left₀ ht.ne',mul_zero] at he
    have hd := disjoint_left_tube r 0 hu (mul_nonneg (inv_pos.mpr ht).le hv)
    rw [leftAt_zero,zero_add] at hd
    exact Set.disjoint_left.mp hd hleft hright

theorem sampleProbeInfo_uniform (ν : CriticalState) (hP : Window P)
    (hi : closure P ⊆ leftArm r u) (hu : 0 ≤ u) (hN : Tendsto N atTop atTop)
    (hs : Tendsto s atTop (𝓝 r)) :
    ∃ C : ℝ, ∀ᶠ j in atTop, ∀ v : ℝ, 0 ≤ v →
      ∀ ω, sampleInfo (planeEntropy ν) (magnify (N j) P) (tube (N j*s j) 0 v) ω ≤ C := by
  have ho : IsOpen (leftArm r u) := (isOpen_tube _ _ _).sdiff isClosed_closedBall
  obtain ⟨d,hd,he⟩ := exists_inside_thickening ho (window_openWing _ _ _).bounded hi
  have hw : Window (thickening (d/2) P) := ⟨isOpen_thickening.measurableSet,
    (window_openWing _ _ _).bounded.subset (subset_closure.trans (he _ (half_lt_self hd)))⟩
  have ht := hs.eventually (eventually_subset_openWing hw (he _ (half_lt_self hd)))
  obtain ⟨L,hL⟩ := hP.bounded.exists_norm_le
  obtain ⟨η,C,hη,_,h⟩ := exists_planeSeparatedBound ν (L+L) (half_pos hd)
  refine ⟨Real.log C,?_⟩
  filter_upwards [hN.eventually (eventually_gt_atTop 0),
    hN.inv_tendsto_atTop.eventually_lt_const hη,ht] with j hn hn' hi'
  intro v hv ω
  have hsep := separated_probe hP hL hi' hu hv hn ω
  have hdis := hsep.disjoint (half_pos hd)
  exact Mutual.cmi_regionEntropy_le_log _ hdis (h.joint (inv_pos.mpr hn) hn'.le hsep hdis)

theorem probeInfo_uniform_moving (ν : CriticalState) (hP : Window P)
    (hi : closure P ⊆ leftArm r u) (hu : 0 ≤ u) (hN : Tendsto N atTop atTop)
    (hs : Tendsto s atTop (𝓝 r)) :
    ∃ C : ℝ, ∀ᶠ j in atTop, ∀ v : ℝ, 0 ≤ v →
      Inner.probeInfo (planeEntropy ν) (magnify (N j) P) (N j*s j) v ≤ C := by
  obtain ⟨C,hC⟩ := sampleProbeInfo_uniform ν hP hi hu hN hs
  refine ⟨C,?_⟩
  filter_upwards [hN.eventually (eventually_gt_atTop 0),hC] with j hn hj
  intro v hv
  obtain ⟨hint,heq⟩ := sampleInfo_average (planeEntropy_empty ν) (hP.magnify hn)
    (window_tube (N j*s j) 0 v)
  rw [Inner.probeInfo,mutualCost,← heq]
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono hint (integrable_const C) (hj v hv)

theorem probeInfo_uniform (ν : CriticalState) (hP : Window P) (hi : closure P ⊆ leftArm r u)
    (hu : 0 ≤ u) (hN : Tendsto N atTop atTop) :
    ∃ C : ℝ, ∀ᶠ j in atTop, ∀ v : ℝ, 0 ≤ v →
      Inner.probeInfo (planeEntropy ν) (magnify (N j) P) (N j*r) v ≤ C :=
  probeInfo_uniform_moving ν hP hi hu hN tendsto_const_nhds

end UniqueCFT.ContactTransfer
end

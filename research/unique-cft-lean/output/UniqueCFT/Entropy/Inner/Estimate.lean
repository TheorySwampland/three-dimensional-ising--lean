module

public import UniqueCFT.Entropy.Inner.Measurable
import UniqueCFT.Entropy.Loop.Nested

/-! Uniform integrated small-angle loss for a fixed probe on the actual
lattice. This combines the radial change of variables with the cap
chain rule before averaging the random displacement and orientation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

open Partition
open scoped Classical

variable {S : Finset Site → ℝ} {P : Set ℂ} {m : ℝ → ℂ → ℝ} {b ε r a u l R : ℝ}

theorem disjoint_left_tube (hp : P ⊆ wing R (-u) 0) (hu : 0 ≤ u) {v : ℝ} (hv : 0 ≤ v) :
    Disjoint (tube R 0 v) P := by
  rw [← ball_union_wing R hv, disjoint_union_left]
  exact ⟨(Set.disjoint_sdiff_right).mono_right hp, (wing_disjoint R hu hv).symm.mono_right hp⟩

private theorem sum_fixed_sites (S : Finset Site → ℝ) (P : Set ℂ) (m : ℝ → ℂ → ℝ)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hrR : r ≤ R) (T : Finset Site)
    (ht : ∀ ω : Circle × ℂ, ω.2 ∈ cell → sites ω (tube R 0 (a*R)) ⊆ T) :
    (∫ ω, capReading S P r (a*r) (fun z => 1 - m r z) ω ∂law) =
      ∫ ω, lossSum S P m a T r ω ∂law := by
  apply integral_congr_ae
  filter_upwards [ae_mem_cell, ae_solo_cap r (a*r)] with ω hω hs
  have hsub : wing r 0 (a*r) ⊆ tube R 0 (a*R) :=
    Set.sdiff_subset.trans ((tube_radius_mono (mul_nonneg ha hr) hrR).trans
      (tube_mono le_rfl (mul_le_mul_of_nonneg_left hrR ha) _))
  have hh := (sites_mono (window_tube _ _ _).bounded hsub ω).trans (ht ω hω)
  refine Eq.trans ?_ (Finset.sum_subset (f := fun i => entryLoss S P m a r ω i) hh ?_)
  · refine Finset.sum_congr rfl fun i hi => ?_
    exact (ite_eq_left (And.intro hi (hs i hi))).symm
  · intro i _ hi
    simp [entryLoss, hi]

/-- For every radius in the prescribed interval the fixed probe stays
inside the left arm. The constants depend on the largest rightward
sweep and on the information of this same probe there. -/
theorem probe_loss_integral (h : Submodular S) (h₀ : S ∅ = 0) (hb : SiteBound S b)
    (hP : Window P) (ha : 0 ≤ a) (hu : 0 ≤ u) (hl : 0 < l) (hlR : l ≤ R)
    (hp : ∀ r ∈ Icc l R, P ⊆ wing r (-(u*r)) 0) (hm : Mask m ε) (hε : 0 ≤ ε) :
    IntegrableOn (fun r => max (probeInfo S P r (a*r) - probeInfo S P r 0 -
      weightedContact S r (u*r) (a*r) (m r)) 0) (Ico l R) ∧
      (∫ r in Ico l R, max (probeInfo S P r (a*r) - probeInfo S P r 0 -
        weightedContact S r (u*r) (a*r) (m r)) 0) ≤ ε * (a*R) * probeInfo S P R (a*R) := by
  obtain ⟨T, hT⟩ := uniform_box (window_tube R 0 (a*R)).bounded
  have hi := integrable_lossSum hb hP hm a l R T
  have hh : ∀ᵐ r ∂volume.restrict (Ico l R),
      max (probeInfo S P r (a*r) - probeInfo S P r 0 -
        weightedContact S r (u*r) (a*r) (m r)) 0 ≤ ∫ ω, lossSum S P m a T r ω ∂law := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
    have hr' := hl.le.trans hr.1
    refine (probe_loss_le h h₀ hb hP (hp r ⟨hr.1, hr.2.le⟩) (mul_nonneg hu hr')
      (mul_nonneg ha hr') (hm.at_radius r) (hm.nonneg r) (hm.le_one r)).trans_eq ?_
    exact sum_fixed_sites S P m ha hr' hr.2.le T hT
  have hm' := hi.integral_prod_left.mono_nonneg
    (measurable_probeLoss h₀ hP u a hm).aestronglyMeasurable
    (Eventually.of_forall fun _ => le_max_right _ _) hh
  refine ⟨hm', (integral_mono_ae hm' hi.integral_prod_left hh).trans ?_⟩
  have hR := hl.le.trans hlR
  have hd := disjoint_left_tube (hp R ⟨hlR, le_rfl⟩) (mul_nonneg hu hR) (mul_nonneg ha hR)
  obtain ⟨hj, he⟩ := sampleInfo_average h₀ hP (window_tube R 0 (a*R))
  change _ ≤ ε * (a*R) * (average S P + average S (tube R 0 (a*R)) -
    average S (P ∪ tube R 0 (a*R)))
  dsimp only [Function.uncurry]
  rw [← he, ← integral_const_mul, integral_integral_swap hi]
  exact integral_mono hi.integral_prod_right (hj.const_mul _)
    (integral_lossSum_le h hb hP hd ha hR hm hε l T)

end UniqueCFT.Entropy.Sweep.Inner
end

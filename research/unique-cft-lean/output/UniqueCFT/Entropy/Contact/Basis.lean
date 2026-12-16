module

public import UniqueCFT.Entropy.Contact.Exhaust
import Mathlib.Topology.MetricSpace.Thickening

/-! A countable family of finite open probes, fixed independently of
the cut radius and the two arm lengths. Small enlargements of the probes
can be chosen independently at each stage of an exhaustion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open TopologicalSpace Set Filter Metric

/-- The index set of all finite unions of basic planar neighborhoods. -/
abbrev ProbeIndex := Finset (countableBasis ℂ)

def probeBase (p : ProbeIndex) : Set ℂ := ⋃ U ∈ (p : Set (countableBasis ℂ)), U.val

theorem isOpen_probeBase (p : ProbeIndex) : IsOpen (probeBase p) :=
  isOpen_biUnion fun U _ => isOpen_of_mem_countableBasis U.property

private theorem exists_basis_inside {A : Set ℂ} {z : ℂ} (ha : IsOpen A) (hz : z ∈ A) :
    ∃ U : countableBasis ℂ, z ∈ U.val ∧ closure U.val ⊆ A := by
  obtain ⟨d,hd,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ha.mem_nhds hz)
  obtain ⟨V,hv,hz',ht⟩ := (isBasis_countableBasis ℂ).exists_subset_of_mem_open
    (mem_ball_self hd) isOpen_ball
  exact ⟨⟨V,hv⟩,hz',(closure_minimal (ht.trans ball_subset_closedBall) isClosed_closedBall).trans hs⟩

theorem exists_probe_exhaustion {A : Set ℂ} (ha : IsOpen A) :
    ∃ p : ℕ → ProbeIndex, OpenExhaustion A (fun n => probeBase (p n)) := by
  classical
  obtain ⟨U,_⟩ := exists_basis_inside isOpen_univ (mem_univ (0 : ℂ))
  have : Nonempty (countableBasis ℂ) := ⟨U⟩
  obtain ⟨b,hb⟩ := exists_surjective_nat (countableBasis ℂ)
  let p (n : ℕ) := ((Finset.range n).image b).filter (fun V => closure V.val ⊆ A)
  refine ⟨p,fun _ => isOpen_probeBase _,?_,?_⟩
  · intro n
    rw [probeBase,(p n).finite_toSet.closure_biUnion]
    exact iUnion₂_subset fun V hv => (Finset.mem_filter.mp hv).2
  · intro z hz
    obtain ⟨V,hz',hv⟩ := exists_basis_inside ha hz
    obtain ⟨d,hd,hv'⟩ := Metric.isOpen_iff.mp (isOpen_of_mem_countableBasis V.property) z hz'
    obtain ⟨i,rfl⟩ := hb V
    refine ⟨d,hd,?_⟩
    filter_upwards [eventually_gt_atTop i] with n hn
    have hi : b i ∈ p n :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn),hv⟩
    exact hv'.trans (subset_iUnion₂_of_subset (b i) hi Subset.rfl)

theorem OpenExhaustion.enlarge {A : Set ℂ} {U V : ℕ → Set ℂ} (h : OpenExhaustion A U)
    (ho : ∀ n, IsOpen (V n)) (hle : ∀ n, U n ⊆ V n)
    (hi : ∀ n, closure (V n) ⊆ A) : OpenExhaustion A V := by
  refine ⟨ho,hi,?_⟩
  intro z hz
  obtain ⟨d,hd,he⟩ := h.cover z hz
  exact ⟨d,hd,he.mono fun n hn => hn.trans (hle n)⟩

theorem thickening_inside {r s : ℝ} (hs : 0 < s) (hrs : r < s) (A : Set ℂ) :
    closure (thickening r A) ⊆ thickening s A :=
  (closure_thickening_subset_cthickening _ _).trans (cthickening_subset_thickening' hs hrs _)

theorem exists_inside_thickening {A U : Set ℂ} (ha : IsOpen A) (hb : Bornology.IsBounded A)
    (hu : closure U ⊆ A) :
    ∃ d : ℝ, 0 < d ∧ ∀ e < d, closure (thickening e U) ⊆ A := by
  obtain ⟨d,hd,he⟩ := (hb.subset (subset_closure.trans hu)).isCompact_closure
    |>.exists_thickening_subset_open ha hu
  rw [thickening_closure] at he
  exact ⟨d,hd,fun _ he' => (thickening_inside hd he' _).trans he⟩

end UniqueCFT.Entropy.Sweep
end

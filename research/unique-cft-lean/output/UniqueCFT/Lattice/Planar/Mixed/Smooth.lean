module

public import UniqueCFT.Lattice.Planar.Mixed.Neighborhood
public import UniqueCFT.Lattice.Narrow.Inward
import Mathlib.Tactic.Linarith

/-! A smooth displacement field with bounded height produces
rectifiably covered seams at every sufficiently small amplitude. Only
the old common interface needs a local interior cone. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.PlanePartition

open Set Narrow Metric Bornology Filter
open scoped Topology

variable {U W V : Set ℂ} {q e : ℂ} {r κ : ℝ} {c : ℂ → ℝ}

def Conical (U V : Set ℂ) : Prop :=
  ∀ z ∈ closure U ∩ closure V, ∃ r κ e, InwardCone U z r κ e

private theorem local_level (h : PlanePartition U W V) (hn : U.Nonempty)
    (hi : InwardCone U q r κ e) (hc : ContDiff ℝ 1 c) (hu : ∀ z, c z ≤ 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      CurveCover (level U V (fun z => t*c z) ∩ ball q r) := by
  obtain ⟨K,hK⟩ := hc.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall q r) (isCompact_closedBall q r)
  have ht : Tendsto (fun t : ℝ => t*(K:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul,id_eq] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (tendsto_id (x := 𝓝 (0:ℝ)))).mul_const (K:ℝ)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hi.radius),
    ht.eventually_lt_const (half_pos hi.width)] with t ht hr hk
  have hp : 0 < t := ht
  apply hi.cover hn inter_subset_right
  · rintro z ⟨⟨hz,he⟩,_⟩
    exact ⟨h.infDist_pos hn hz,he.trans_le
      ((mul_le_of_le_one_right hp.le (hu z)).trans (le_of_lt hr))⟩
  rintro z ⟨⟨_,he⟩,hz⟩ w ⟨⟨_,hf⟩,hw⟩
  have hl := hK.dist_le_mul _ (ball_subset_closedBall hz) _ (ball_subset_closedBall hw)
  rw [Real.dist_eq,dist_comm z w] at hl
  rw [he,hf]
  dsimp only
  rw [←mul_sub]
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hl) hp.le).trans (by
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right hk.le dist_nonneg)

theorem smooth_level (h : PlanePartition U W V) (hn : U.Nonempty)
    (hb : IsBounded U ∨ IsBounded V) (hi : Conical U V)
    (hc : ContDiff ℝ 1 c) (hu : ∀ z, c z ≤ 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, CurveCover (level U V (fun z => t*c z)) := by
  let K := closure U ∩ closure V
  choose r κ e H using fun q : K => hi q q.property
  let O := fun q : K => ball q.val (r q)
  have hv : K ⊆ ⋃ q, O q := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (H ⟨z,hz⟩).radius⟩
  obtain ⟨s,hs⟩ := (interface_compact hb).elim_finite_subcover O (fun _ => isOpen_ball) hv
  have ho : IsOpen (⋃ q ∈ s, O q) := isOpen_biUnion fun _ _ => isOpen_ball
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ q ∈ s,
      CurveCover (level U V (fun z => t*c z) ∩ O q) :=
    (eventually_all_finset _).mpr fun q _ => local_level h hn (H q) hc hu
  filter_upwards [hh,thin_covered hn hb ho hs,self_mem_nhdsWithin] with t hd ht hp
  apply (CurveCover.biUnion s hd).mono
  rintro z ⟨hz,he⟩
  have hle : infDist z U ≤ t := he.trans_le (mul_le_of_le_one_right (show 0 < t from hp).le (hu z))
  obtain ⟨q,hq,hz'⟩ := mem_iUnion₂.mp (ht z hz hle)
  exact mem_iUnion₂.mpr ⟨q,hq,⟨hz,he⟩,hz'⟩

theorem smooth_partition (h : PlanePartition U W V) (hn : U.Nonempty)
    (hb : IsBounded U ∨ IsBounded V) (hi : Conical U V)
    (hc : ContDiff ℝ 1 c) (hu : ∀ z, c z ≤ 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      PlanePartition (grow U V (fun z => t*c z)) W (rest U V (fun z => t*c z)) :=
  (smooth_level h hn hb hi hc hu).mono fun _ he => h.deform (continuous_const.mul hc.continuous) he

end UniqueCFT.Entropy.Planar.PlanePartition
end

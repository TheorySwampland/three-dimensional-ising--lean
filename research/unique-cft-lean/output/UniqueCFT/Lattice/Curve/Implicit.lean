module

public import UniqueCFT.Lattice.Curve.RollingCone
public import UniqueCFT.Geometry.Kelvin.LevelBall
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith

/-! Ordinary points of a mixed interface described by a regular
implicit equation. The defining function is needed only on a
neighborhood of the point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Narrow Geometry.Kelvin Planar PlanePartition Set Metric Filter
open scoped Topology

variable {U W V : Set ℂ} {q : ℂ} {f : ℂ → ℝ}

theorem RegularPoint.of_level (h : PlanePartition U W V)
    (hs : ∀ᶠ z in 𝓝 q, z ∈ U ↔ f z < 0)
    (hv : ∀ᶠ z in 𝓝 q, z ∉ closure U → z ∈ V)
    (hf : ContDiff ℝ 2 f) (hq : fderiv ℝ f q ≠ 0) : RegularPoint U V q := by
  obtain ⟨l,a,hl,ha,he,hr⟩ := uniform_level hf hq hs
  obtain ⟨r,hp,hi⟩ := Metric.mem_nhds_iff.mp (hs.and hv)
  have hm : ‖-levelNormal f q‖ = 1 := by rw [norm_neg,he]
  refine RegularPoint.of_balls h hm (lt_min hl hp) ha
    (show (1:ℝ)/2 ∈ Ioc 0 1 by norm_num)
    (fun z hz => (hi (ball_subset_ball (min_le_right _ _) hz)).2) ?_
  intro p hP hh
  have hd : p ∈ ball q r := ball_subset_ball (min_le_right _ _) hh
  have hn : 0 ≤ f p := le_of_not_gt fun hu =>
    disjoint_left.mp (away_closure h.left h.left_right) ((hi hd).1.mpr hu) hP.2
  have hu : f p ≤ 0 := by
    by_contra! he
    have ho : IsOpen (ball q r ∩ {z | 0 < f z}) :=
      isOpen_ball.inter (isOpen_lt continuous_const hf.continuous)
    obtain ⟨z,hz,hz'⟩ := _root_.mem_closure_iff.mp hP.1 _ ho ⟨hd,he⟩
    exact (hi hz.1).1.mp hz' |>.not_gt hz.2
  rw [neg_neg]
  exact ⟨_,hr p (ball_subset_ball (min_le_left _ _) hh) (le_antisymm hu hn)⟩

theorem RegularPoint.of_smooth (h : PlanePartition U W V)
    (hs : ∀ᶠ z in 𝓝 q, (z ∈ U ↔ f z < 0) ∧ (z ∈ V ↔ 0 < f z))
    (hf : ContDiff ℝ 2 f) (hq : fderiv ℝ f q ≠ 0) : RegularPoint U V q := by
  refine RegularPoint.of_level h (hs.mono fun _ h => h.1) ?_ hf hq
  have hc := (hf.continuous_fderiv (by norm_num)).continuousAt.eventually_ne hq
  filter_upwards [hs,eventually_eventually_nhds.mpr hs,hc] with p hp hnear hn hp'
  apply hp.2.mpr
  by_contra! hle
  have hm : IsLocalMin f p := by
    have hu := isClosed_closure.isOpen_compl.mem_nhds hp'
    filter_upwards [hu,hnear] with z hz hh
    exact hle.trans (le_of_not_gt fun hg => hz (subset_closure (hh.1.mpr hg)))
  exact hn hm.fderiv_eq_zero

theorem RegularPoint.of_outer {W : Set ℂ}
    (h : PlanePartition U W (closure (U ∪ W))ᶜ) (hw : q ∉ closure W)
    (hs : ∀ᶠ z in 𝓝 q, z ∈ U ↔ f z < 0)
    (hf : ContDiff ℝ 2 f) (hq : fderiv ℝ f q ≠ 0) :
    RegularPoint U (closure (U ∪ W))ᶜ q := by
  refine RegularPoint.of_level h hs ?_ hf hq
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hw] with z hz hu
  rw [closure_union]
  exact fun hh => hh.elim hu hz

end UniqueCFT.Entropy.Sweep.Curve
end

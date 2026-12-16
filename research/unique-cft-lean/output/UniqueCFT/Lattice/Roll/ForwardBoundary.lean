module

public import UniqueCFT.Geometry.Roll.ForwardOrbit
public import UniqueCFT.Geometry.Roll.ForwardMap
public import UniqueCFT.Lattice.Narrow.Separator
public import UniqueCFT.Lattice.Planar.SeamLimit
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Rectifiable covers for all three active wings, including the
fractionally moved rear wing. The pole need only be avoided on the
closed wing, not along auxiliary segments connecting its curves. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Set Metric Real Narrow

variable {d ψ k κ x h : ℝ}

theorem Travel.cover {c v : ℝ → ℂ} (p : Travel c v)
    (hk : |k| ≤ 1) (hh : 0 ≤ h) (hr : ∀ t ∈ Icc 0 h, 0 ≤ 1+k*t) :
    CurveCover (_root_.frontier (drift c k h)) :=
  ((((CurveCover.sphere _ _).union (CurveCover.sphere _ _)).union
    (CurveCover.smooth hh (p.smooth _ _).contDiffOn)).union
      (CurveCover.smooth hh (p.smooth _ _).contDiffOn)).mono (p.frontier hk hr)

theorem disk_curve : CurveCover (frontier (ball (0:ℂ) 1)) :=
  (CurveCover.sphere _ _).mono frontier_ball_subset_sphere

theorem closed_disk_curve : CurveCover (frontier (closedBall (0:ℂ) 1)) :=
  (CurveCover.sphere _ _).mono frontier_closedBall_subset_sphere

theorem linear_curve (hκ : κ ∈ Icc 0 1) (hh : h ∈ Icc 0 1) :
    CurveCover (frontier (linear κ h)) := by
  rw [linear,drift_linear]
  refine (straight_travel.cover (k := -κ) (by rw [abs_neg,abs_of_nonneg hκ.1]; exact hκ.2)
    hh.1 ?_).frontier_diff closed_disk_curve
  intro s hs
  linarith only [hs.2,hh.2,mul_le_mul_of_nonneg_right hκ.2 hs.1]

theorem front_curve (hd : 0 < d) (hk : k ∈ Icc 0 1) (hh : 0 ≤ h) :
    CurveCover (frontier (front d k h)) := by
  rw [front,drift_front,arc_front]
  refine ((arc_travel hd (by norm_num : (1:ℝ)^2=1)).cover (k := k)
    (by rw [abs_of_nonneg hk.1]; exact hk.2) hh ?_).frontier_diff closed_disk_curve
  exact fun _ hs => add_nonneg zero_le_one (mul_nonneg hk.1 hs.1)

theorem rear_curve (hd : 0 < d) (hp : 0 ≤ ψ) : CurveCover (frontier (rear d ψ)) := by
  rw [rear,drift_rear hd,arc_rear]
  refine ((arc_travel hd (by norm_num : (-1:ℝ)^2=1)).cover (k := 0) (by norm_num)
    (mul_nonneg hd.le hp) ?_).frontier_diff closed_disk_curve
  intro s _
  simp

theorem smooth_cover {A : Set ℂ} {f : ℂ → ℂ} {r : ℝ} (hc : CurveCover A)
    (ha : A ⊆ closedBall 0 r) (hf : ContDiffOn ℝ 1 f (closedBall 0 r)) :
    CurveCover (f '' A) := by
  obtain ⟨_,hl⟩ := hf.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0:ℂ) r) (isCompact_closedBall _ _)
  obtain ⟨u,hu,he⟩ := hl.extend_finite_dimension
  obtain ⟨γ,a,b,hab,hγ,hs⟩ := hc
  refine ⟨u ∘ γ,a,b,hab,hu.comp_boundedVariationOn hγ,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨t,ht,rfl⟩ := hs hz
  exact ⟨t,ht,(he (ha hz)).symm⟩

theorem rear_image_curve (hd : d ∈ Icc (3/2) 3) (hp : 0 ≤ ψ) (hx : |x| ≤ 1/32) :
    CurveCover (frontier (g x '' rear d ψ)) := by
  have hd' : 0 < d := by linarith only [hd.1]
  have hm : ContDiffOn ℝ 1 (g x) (closedBall 0 7) := by
    have he : ∀ z ∈ closedBall (0:ℂ) 7, 1+(x:ℂ)*z ≠ 0 :=
      fun _ hz => g_den ((mul_le_mul hx (mem_closedBall_zero_iff.mp hz) (norm_nonneg _)
        (by norm_num)).trans_lt (by norm_num))
    have hh : ContDiffOn ℂ 1 (g x) (closedBall 0 7) :=
      (contDiffOn_id.add (contDiffOn_const (c := (x:ℂ)))).div
        (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)) he
    exact hh.restrict_scalars ℝ
  have hs : closure (rear d ψ) ⊆ closedBall 0 7 :=
    fun _ hz => mem_closedBall_zero_iff.mpr (rear_bound hd hz)
  have hc := (compact_rear hd ψ).image_of_continuousOn (hm.continuousOn.mono hs)
  refine (smooth_cover (rear_curve hd' hp) (frontier_subset_closure.trans hs) hm).mono ?_
  rw [(image_rear_open hd hx ψ).frontier_eq,(open_rear _ _).frontier_eq]
  rintro z ⟨hz,hn⟩
  obtain ⟨w,hw,rfl⟩ := closure_minimal (image_mono subset_closure) hc.isClosed hz
  exact ⟨w,⟨hw,fun he => hn ⟨w,he,rfl⟩⟩,rfl⟩

end UniqueCFT.Geometry.Roll
end

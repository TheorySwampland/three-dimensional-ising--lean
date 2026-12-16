module

public import UniqueCFT.Geometry.Collar.LargeHull
public import UniqueCFT.Lattice.Narrow.Projection
public import UniqueCFT.Lattice.Planar.SeamLimit
public import UniqueCFT.Lattice.Curve.OuterReading
public import UniqueCFT.Entropy.Curve.Lower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The outer boundaries are rectifiable graphs in the vertical
coordinate. Joining the wings to the disk omits at most part of
the original circular rim. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Set Metric Narrow Entropy.Sweep

variable {r t u ξ : ℝ} {z w : ℂ} {i : Bool}

theorem large_windows (t u : ℝ) (hr : 0 < r) (hξ : 0 < ξ) :
    Curve.Windows (ball 0 r) (large r t u ξ false) (large r t u ξ true) :=
  ⟨isOpen_ball,large_open _ _ _ _ _,large_open _ _ _ _ _,isBounded_ball,
    large_bounded _ _ _ _ _,large_bounded _ _ _ _ _,large_base _ _ _ _ _,
    large_base _ _ _ _ _,(large_disjoint hr hξ).mono subset_closure subset_closure⟩

private theorem edge_chord (g : Sector t u) (hξ : 0 < ξ) (hs : ξ ≤ u/4)
    (hz : 2*ξ*‖z‖ - ξ*r = largeSide t u i z)
    (hw : 2*ξ*‖w‖ - ξ*r = largeSide t u i w) : dist z w ≤ 6*|z.im/u-w.im/u| := by
  have hi : |across t u z - across t u w| = |largeSide t u i z - largeSide t u i w| := by
    cases i
    · rfl
    simp only [largeSide,↓reduceIte,neg_sub_neg,abs_sub_comm]
  have ha : |across t u z - across t u w| ≤ 2*ξ * dist z w := by
    rw [hi,←hz,←hw,sub_sub_sub_cancel_right,←mul_sub,abs_mul,abs_of_pos (mul_pos two_pos hξ),dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (mul_pos two_pos hξ).le
  have he : u * (z.re-w.re) = t*(|z.im|-|w.im|) - (across t u z - across t u w) := by
    unfold across; ring
  have hb : u * |z.re-w.re| ≤ t * |z.im-w.im| + 2*ξ * dist z w := by
    rw [← abs_of_pos g.vertical,← abs_mul,he]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos g.horizontal]
    exact add_le_add (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) g.horizontal.le) ha
  have hd : dist z w ≤ |z.re-w.re| + |z.im-w.im| := by
    rw [dist_eq_norm,←Complex.sub_re,←Complex.sub_im]
    exact Complex.norm_le_abs_re_add_abs_im _
  rw [←sub_div,abs_div,abs_of_pos g.vertical,←mul_div_assoc,le_div_iff₀ g.vertical]
  linarith only [hb,mul_le_mul_of_nonneg_left hd g.vertical.le,
    mul_le_mul_of_nonneg_right hs (dist_nonneg (x := z) (y := w)),
    mul_le_of_le_one_left (abs_nonneg (z.im-w.im)) g.t_le,
    mul_le_of_le_one_left (abs_nonneg (z.im-w.im)) g.u_le,abs_nonneg (z.im-w.im)]

theorem largeCap_cover (g : Sector t u) (r : ℝ) (hξ : 0 < ξ) (hs : ξ ≤ u/4) (i : Bool) :
    CurveCover (frontier (largeCap r t u ξ i)) := by
  let A := {z : ℂ | 2*ξ*‖z‖ - ξ*r < largeSide t u i z}
  have he (z : ℂ) (hz : z ∈ frontier A) : 2*ξ*‖z‖ - ξ*r = largeSide t u i z :=
    frontier_lt_subset_eq (by fun_prop) (largeSide_continuous t u i) hz
  have ha : CurveCover (closure (ball (0:ℂ) (20*r)) ∩ frontier A) := by
    apply CurveCover.of_projection (isBounded_ball.closure.subset inter_subset_left)
      (show Continuous (fun z : ℂ => z.im/u) by fun_prop)
    exact fun z hz w hw => edge_chord g hξ hs (he z hz.2) (he w hw.2)
  apply ((CurveCover.sphere 0 (20*r)).union ha).mono
  exact (frontier_inter_subset _ _).trans (union_subset_union
    (inter_subset_left.trans frontier_ball_subset_sphere) Subset.rfl)

theorem large_cover (g : Sector t u) (hr : 0 < r) (hξ : 0 < ξ) (hs : ξ ≤ u/4) (i : Bool) :
    CurveCover (frontier (large r t u ξ i)) :=
  (largeCap_cover g r hξ hs i).frontier_diff
    (by rw [frontier_closedBall _ hr.ne']; exact CurveCover.sphere _ _)

theorem large_seam (r t u ξ : ℝ) :
    Curve.OffSeam (ball 0 r ∪ large r t u ξ false ∪ large r t u ξ true) (largeHull r t u ξ) := by
  refine ⟨sphere 0 r,CurveCover.sphere _ _,?_⟩
  intro z hz
  simp only [largeHull,large,mem_union,mem_sdiff]
  by_cases h : z ∈ closedBall (0:ℂ) r
  · have hh : z ∈ ball (0:ℂ) r :=
      mem_ball.mpr ((mem_closedBall.mp h).lt_of_ne fun he => hz (mem_sphere.mpr he))
    simp [hh]
  simp [h]

end UniqueCFT.Geometry.Collar.Band
end

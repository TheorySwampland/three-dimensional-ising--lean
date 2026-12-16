module

public import UniqueCFT.Lattice.Loop.Splice.Distant
import UniqueCFT.Lattice.Planar.SeamLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The fixed windows immediately next to the tangent point. A small
piece of the larger supporting circle is kept on each side. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Set Metric Narrow Anchor Curve Geometry.Collar.Chart

def tip (g : Bend) (r : ℝ) (i : Bool) :=
  {z : ℂ | 0 < orient i z.re ∧ orient i z.re < g.d/8 ∧ r/2 < z.im ∧ z ∈ cap r g.T}

theorem tip_eq (g : Bend) (r : ℝ) (i : Bool) :
    tip g r i = {z : ℂ | 0 < orient i z.re} ∩
      ({z : ℂ | orient i z.re < g.d/8} ∩ ({z : ℂ | r/2 < z.im} ∩ cap r g.T)) := rfl

theorem continuous_orient_re (i : Bool) :
    Continuous (fun z : ℂ => orient i z.re) := by
  cases i
  · exact Complex.continuous_re
  exact Complex.continuous_re.neg

theorem open_tip (g : Bend) (r : ℝ) (i : Bool) : IsOpen (tip g r i) := by
  rw [tip_eq]
  exact (isOpen_lt continuous_const (continuous_orient_re i)).inter
    ((isOpen_lt (continuous_orient_re i) continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter (cap_open r g.T)))

theorem edge_tip (g : Bend) (r : ℝ) (i : Bool) : Edge (tip g r i) := by
  have he (c R : ℝ) : CurveCover {z : ℂ | orient i z.re = c ∧ ‖z‖ ≤ R} := by
    cases i
    · exact level_re c R
    apply (level_re (-c) R).mono
    intro z hz
    exact ⟨(neg_eq_iff_eq_neg.mp hz.1),hz.2⟩
  rw [tip_eq]
  exact (Edge.reverse (continuous_orient_re i) continuous_const (he 0)).inter
    ((Edge.lt (continuous_orient_re i) continuous_const (he _)).inter
      ((Edge.reverse Complex.continuous_im continuous_const (level_im _)).inter (cap_edge r g.T)))

namespace Guard

variable {g : Bend} {r b L : ℝ} {z : ℂ} {i : Bool} (h : Guard g r b)

theorem tip_bounds (hz : z ∈ tip g r i) :
    |z.re| < g.d/8 ∧ r/2 < z.im ∧ z.im < r := by
  have hy := (pole_below (show dist (z + pole r) (pole g.T) < g.T from hz.2.2.2)).2.2
  simp only [pole,Complex.add_im] at hy
  exact ⟨by rw [←abs_orient i,abs_of_pos hz.1]; exact hz.2.1,hz.2.2.1,by linarith only [hy]⟩

include h

theorem tip_norm (hz : z ∈ tip g r i) : ‖z‖ < 2*r := by
  obtain ⟨hx,hl,hu⟩ := tip_bounds hz
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
  rw [abs_of_pos ((half_pos h.reserve.pos).trans hl)]
  linarith only [hx,hu,h.thickness,h.reserve.pos]

theorem tip_curve (i : Bool) :
    CurveCover (frontier (tip g r i \ closedBall 0 r)) := by
  have hb : Bornology.IsBounded (tip g r i) := isBounded_ball.subset
    (show tip g r i ⊆ ball (0:ℂ) (2*r) from fun _ hz => mem_ball_zero_iff.mpr (h.tip_norm hz))
  exact ((edge_tip _ _ _).cover hb).frontier_diff
    ((CurveCover.sphere _ _).mono frontier_closedBall_subset_sphere)

theorem tip_height (hz : z ∈ tip g r i \ closedBall 0 r) :
    0 < height r z ∧ height r z < curvature * gap r z := by
  have hn : r < ‖z‖ := lt_of_not_ge (by simpa only [mem_closedBall,dist_zero_right] using hz.2)
  have hr : 0 < height r z := by
    rw [height_norm,sub_pos]
    exact (sq_lt_sq₀ h.reserve.pos.le (norm_nonneg _)).mpr hn
  have hp := gap_pos hr
  have hy := (tip_bounds hz.1).2.2
  refine ⟨hr,?_⟩
  rw [height,Complex.normSq_apply,curvature,gap]
  rw [gap] at hp
  linarith only [hp,mul_lt_mul_of_pos_left hy h.reserve.pos]

end Guard
end UniqueCFT.Entropy.Sweep.Splice
end

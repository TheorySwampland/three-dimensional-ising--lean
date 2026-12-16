module

public import UniqueCFT.Geometry.Collar.Disk
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A parabolic bound on height suffices on both sides of the
separating circle. The region includes its boundary, so it also
controls the pole on the closure of an open probe. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Chart

open Complex Metric Set

structure Scale (r a b K : ℝ) : Prop where
  radius : 0 < r
  size : 0 < b
  curvature : 0 ≤ K
  lower : b*K < a
  upper : 4*a*b*K < 1

def window (r b K : ℝ) := {z : ℂ |
  height r z ≤ K*gap r z ∧ gap r z ≤ 2*|axis r b z|}

theorem window_closed (r b K : ℝ) : IsClosed (window r b K) := by
  have hx : Continuous (height r) := by
    unfold height
    simp only [normSq_eq_norm_sq]
    fun_prop
  have hg : Continuous (gap r) := by unfold gap; fun_prop
  have ha : Continuous (axis r b) := by unfold axis; fun_prop
  exact (isClosed_le hx (hg.const_mul K)).inter (isClosed_le hg (ha.abs.const_mul 2))

variable {r a b K : ℝ} {z : ℂ}

theorem weight_bound (hg : 0 < gap r z) (hw : gap r z ≤ 2*|axis r b z|) :
    gap r z ≤ 4 * weight r b z := by
  have hs := (sq_le_sq₀ hg.le (by positivity)).mpr hw
  rw [mul_pow,sq_abs] at hs
  apply le_of_mul_le_mul_left _ hg
  nlinarith only [hs,weight_identity r b z,sq_nonneg (b * height r z)]

namespace Scale

theorem pos (h : Scale r a b K) : 0 < a :=
  (mul_nonneg h.size.le h.curvature).trans_lt h.lower

theorem side (h : Scale r a b K) (hz : 0 < height r z) (hw : z ∈ window r b K) :
    a*b*height r z < weight r b z ∧ a*b*height r z < a^2*gap r z := by
  have hg := gap_pos hz
  have ha := h.pos
  have hb := h.size
  have hu := mul_le_mul_of_nonneg_left hw.1 (mul_pos ha hb).le
  constructor
  · have hl := mul_lt_mul_of_pos_right h.upper hg
    linarith only [hl,hu,weight_bound hg hw.2]
  have hl := mul_lt_mul_of_pos_right h.lower (mul_pos ha hg)
  linarith only [hl,hu]

theorem regular (h : Scale r a b K) (hw : z ∈ window r b K) : den r a b z ≠ 0 := by
  rcases le_or_gt (height r z) 0 with hz | hz
  · exact den_ne h.radius h.pos h.size hz
  obtain ⟨hl,hr⟩ := h.side hz hw
  rw [← normSq_pos,den_identity]
  linarith only [hl,hr]

theorem exterior (h : Scale r a b K) (hz : 0 < height r z) (hw : z ∈ window r b K) :
    0 < height 1 (move r a b z) := by
  have hd := h.regular hw
  rw [move_height hd]
  have ha := h.pos
  have hb := h.size
  exact div_pos (by positivity) (normSq_pos.mpr hd)

theorem strip (h : Scale r a b K) (hz : 0 < height r z) (hw : z ∈ window r b K) :
    |(move r a b z).im| < 1 := by
  obtain ⟨hl,hr⟩ := h.side hz hw
  have hd := normSq_pos.mpr (h.regular hw)
  rw [move_im,abs_div,abs_of_pos hd,div_lt_one hd,den_identity,abs_lt]
  constructor <;> linarith only [hl,hr]

theorem regular_on {U V : Set ℂ} (h : Scale r a b K)
    (hu : U ⊆ window r b K) (hv : V ⊆ window r b K) :
    ∀ z ∈ closure (ball (0 : ℂ) r ∪ U ∪ V), C a b*z + D r a b ≠ 0 := by
  rw [closure_union,closure_union]
  intro z hz
  rcases hz with (hz|hz)|hz
  · exact den_ne h.radius h.pos h.size
      ((mem_closed_iff h.radius).mp (closure_ball_subset_closedBall hz))
  · exact h.regular (closure_minimal hu (window_closed _ _ _) hz)
  exact h.regular (closure_minimal hv (window_closed _ _ _) hz)

end Scale
end UniqueCFT.Geometry.Collar.Chart
end

module

public import UniqueCFT.Entropy.Splice.Exterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Assigning the free sites. All points sufficiently far away
belong to the reversed wing, so the other portion is a bounded
window before any truncation radius is chosen. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Anchor Set Metric Geometry.Collar.Chart

def reserveWing (r b : ℝ) := wake r b ∪ sphere (pole r) r

def first (g : Bend) (r b : ℝ) := free g r \ g.flip (reserveWing r b)

variable {g : Bend} {z : ℂ} {r b : ℝ}

theorem flip_window {U : Set ℂ} (g : Bend) (hu : Window U) : Window (g.flip U) := by
  refine ⟨hu.measurable.preimage g.measurable_rev,?_⟩
  obtain ⟨R,hR⟩ := hu.bounded.exists_norm_le
  let p : ℂ := ⟨g.X,-g.Y⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨‖p‖+R,fun z hz => ?_⟩
  have hh := norm_sub_le p (p-z)
  rw [sub_sub_cancel] at hh
  exact hh.trans (add_le_add le_rfl (hR _ hz))

namespace Guard

variable (h : Guard g r b)
include h

theorem remote (hz : z ∈ free g r) (hn : r/2 ≤ ‖z‖) : z ∈ reserveWing r b := by
  rcases (free_out hz).eq_or_lt with ht|ht
  · exact Or.inr ht.symm
  have h₁ : 0 < ‖z‖ := (half_pos h.reserve.pos).trans_le hn
  have h₂ : r ≤ 2*‖z‖ := by linarith only [hn]
  have h₃ := mul_le_mul_of_nonneg_right h₂ h₁.le
  have hg : gap r (z-pole r) = ‖z‖^2 := by
    rw [shifted_gap,Complex.sq_norm,Complex.normSq_apply,pow_two,pow_two]
  refine Or.inl ⟨above h.reserve.pos ht,?_,?_⟩
  · have hu := mul_le_mul_of_nonneg_left
      ((le_abs_self z.im).trans (Complex.abs_im_le_norm z)) h.reserve.pos.le
    rw [shifted_height,curvature,← shifted_gap r z,hg]
    linarith only [hu,h₃,sq_pos_of_pos h₁]
  rw [hg]
  have hu := mul_le_mul_of_nonneg_left
    ((le_abs_self z.re).trans (Complex.abs_re_le_norm z)) (mul_pos h.size h.reserve.pos).le
  have hv := mul_le_mul_of_nonneg_right h.small (mul_pos h.reserve.pos h₁).le
  linarith only [hu,hv,h₃,sq_pos_of_pos h₁]

theorem on_left (hz : z ∈ free g r) (hx : z.re ≤ g.X/2) : z ∈ reserveWing r b := by
  rcases le_or_gt (r/2) ‖z‖ with hn|hn
  · exact h.remote hz hn
  have hx' : z.re ≤ 0 := le_of_not_gt fun hu => h.no_center hz hn
    ⟨hu,by linarith only [hx,g.wide]⟩
  rcases (free_out hz).eq_or_lt with ht|ht
  · exact Or.inr ht.symm
  have hh := above h.reserve.pos ht
  refine Or.inl ⟨hh,h.curvature_bound hz hx' hh,lt_of_le_of_lt ?_ (gap_pos hh)⟩
  exact mul_nonpos_of_nonneg_of_nonpos zero_le_two
    (mul_nonpos_of_nonneg_of_nonpos h.size.le
      (mul_nonpos_of_nonneg_of_nonpos (mul_pos two_pos h.reserve.pos).le hx'))

theorem cover : free g r ⊆ reserveWing r b ∪ g.flip (reserveWing r b) := by
  intro z hz
  rcases le_total z.re (g.X/2) with hx|hx
  · exact Or.inl (h.on_left hz hx)
  exact Or.inr (h.on_left (free_rev hz) (show g.X-z.re ≤ g.X/2 by linarith only [hx]))

theorem window_first : Window (first g r b) := by
  have hm := ((g.window_active.measurable.union (g.window_filled r).measurable).union
    (g.window_far r).measurable).compl
  have ht := ((wake_open r b).measurableSet.union
    (show MeasurableSet (sphere (pole r) r) from isClosed_sphere.measurableSet)).preimage g.measurable_rev
  refine ⟨hm.diff ht,(flip_window g (window_ball 0 (r/2))).bounded.subset ?_⟩
  intro z hz
  change dist (g.rev z) 0 < r/2
  rw [dist_zero_right]
  exact lt_of_not_ge fun ht => hz.2 (h.remote (free_rev hz.1) ht)

theorem first_cover : first g r b ⊆ reserveWing r b :=
  fun _ hz => (h.cover hz.1).resolve_right hz.2

end Guard
end UniqueCFT.Entropy.Sweep.Splice
end

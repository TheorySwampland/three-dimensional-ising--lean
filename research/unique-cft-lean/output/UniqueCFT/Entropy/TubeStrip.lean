module

public import UniqueCFT.Entropy.TubeArea
public import UniqueCFT.Entropy.TubeExcess
public import UniqueCFT.Entropy.SweepUnfold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Straight tubes and uncapped rectangles have exactly the same entropy
rate. All estimates use physical Euclidean area and the single-site budget. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Set Metric Filter
open scoped Topology
variable {S : Finset Site → ℝ} {r b t u : ℝ}

/-- Entropy of a rectangle of full width w and length l. -/
def stripCost (S : Finset Site → ℝ) (w l : ℝ) : ℝ := average S (strip (w / 2) 0 l)

/-- Entropy per unit length of the straight strip of full width w. -/
def stripRate (S : Finset Site → ℝ) (w : ℝ) : ℝ :=
  limUnder atTop (fun l => stripCost S w l / l)

theorem cost_increment_bound (hb : SiteBound S b) (hr : 0 ≤ r) (hu : 0 ≤ u) (ht : 0 ≤ t) :
    |cost S r (u + t) - cost S r u| ≤ t * (2 * r * b) := by
  have h := average_abs_sub_le hb (window_tube r 0 (u+t)) (window_tube r 0 u)
  rw [area_tube_increment hr hu ht,
    sdiff_eq_empty.mpr (tube_mono le_rfl (le_add_of_nonneg_right ht) r),
    measureReal_empty, add_zero, mul_assoc] at h
  exact h

theorem diskCost_increment_bound (hb : SiteBound S b) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    |diskCost S (r + t) - diskCost S r| ≤ t * (Real.pi * (2 * r + t) * b) := by
  have h := average_abs_sub_le hb (window_ball 0 (r+t)) (window_ball 0 r)
  rw [area_shell hr ht, sdiff_eq_empty.mpr (ball_subset_ball (le_add_of_nonneg_right ht)),
    measureReal_empty, add_zero, mul_assoc] at h
  exact h

/-- Removing both caps costs a bounded amount independent of the length. -/
theorem strip_sub_cost_bound (hb : SiteBound S b) (hr : 0 ≤ r) (l : ℝ) :
    |stripCost S (2*r) l - cost S r l| ≤ (Real.pi * r^2 + Real.pi * r^2) * b := by
  have hi := average_abs_sub_le hb (window_strip r 0 l) (window_tube r 0 l)
  rw [sdiff_eq_empty.mpr (strip_subset_tube r 0 l), measureReal_empty, zero_add] at hi
  rw [stripCost, mul_div_cancel_left₀ r (show (2 : ℝ) ≠ 0 by norm_num)]
  have hz := measureReal_mono (μ := volume) (tube_sdiff_strip_subset r 0 l)
    (isBounded_ball.union isBounded_ball).measure_lt_top.ne
  have ha := hz.trans (measureReal_union_le _ _)
  rw [area_ball _ hr, area_ball _ hr] at ha
  exact hi.trans (mul_le_mul_of_nonneg_right ha ((abs_nonneg _).trans (hb 0 ∅)))

theorem tendsto_stripCost_div (h : Submodular S) (hs : TranslationInvariant S)
    (hp : ∀ s, 0 ≤ S s) (hb : SiteBound S b) (hr : 0 ≤ r) :
    Tendsto (fun l => stripCost S (2*r) l / l) atTop (𝓝 (lineRate S r)) := by
  have ht : Tendsto (fun l => (stripCost S (2*r) l - cost S r l) / l) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
      (tendsto_const_nhds (x := (Real.pi * r^2 + Real.pi * r^2) * b) |>.div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with l hl
    rw [sub_zero, Real.norm_eq_abs, abs_div, abs_of_pos hl]
    exact div_le_div_of_nonneg_right (strip_sub_cost_bound hb hr l) hl.le
  simpa only [sub_div, sub_add_cancel, zero_add] using ht.add (tendsto_lineRate h hs hp r)

theorem stripRate_eq_lineRate (h : Submodular S) (hs : TranslationInvariant S)
    (hp : ∀ s, 0 ≤ S s) (hb : SiteBound S b) (hr : 0 ≤ r) :
    stripRate S (2 * r) = lineRate S r :=
  (tendsto_stripCost_div h hs hp hb hr).limUnder_eq

theorem tendsto_stripRate (h : Submodular S) (hs : TranslationInvariant S)
    (hp : ∀ s, 0 ≤ S s) (hb : SiteBound S b) {w : ℝ} (hw : 0 ≤ w) :
    Tendsto (fun l => stripCost S w l / l) atTop (𝓝 (stripRate S w)) := by
  have ht := tendsto_stripCost_div h hs hp hb (show 0 ≤ w / 2 by linarith)
  rw [mul_div_cancel₀ _ (show (2 : ℝ) ≠ 0 by norm_num)] at ht
  rw [stripRate, ht.limUnder_eq]
  exact ht

end UniqueCFT.Entropy.Sweep
end

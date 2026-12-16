module

public import UniqueCFT.Entropy.Inner.Polygon.Stability
public import UniqueCFT.Entropy.Inner.Polygon.Corridor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The selected front cost is controlled by the excess horizontal
derivative. The same time increment δ that thickens the front may
truncate the rear to a finite interval of length at most 1/δ. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open MeasureTheory Set Filter Metric
open scoped Topology

open Real TwoSided
open UniqueCFT.Geometry.Polygon

variable {S : Finset Site → ℝ} {M r l η q d : ℝ} {n : ℕ}

theorem frontCost_limit (h : StripEntropy S M) (hn : 2 ≤ n) (hl : 0 ≤ l) (hr : 0 < r)
    (hη : η ∈ Icc 0 (turn n)) :
    let A := rounded n l r
    Tendsto (fun δ => frontCost S r (extend A (-δ) δ) (extend A (-δ⁻¹) (-δ)) η)
      (𝓝[>] (0:ℝ)) (𝓝 (frontCost S r A (leftReach A) η)) := by
  let A := rounded n l r
  have ha := open_rounded n l r
  let G (B : Set ℂ) (θ : ℝ) := rootCost S B (capPoint r 0 θ)
  have hm {B : Set ℂ} (ho : IsOpen B) : Measurable (G B) :=
    measurable_rootCost S (K := fun _ => B) (measurable_snd ho.measurableSet)
      (measurable_capPoint measurable_const measurable_const measurable_id)
  apply tendsto_integral_filter_of_dominated_convergence
    (F := fun δ θ => r * sin θ *
      (G (extend A (-δ) δ) θ - G (extend A (-δ⁻¹) (-δ)) θ))
    (f := fun θ => r * sin θ * (G A θ - G (leftReach A) θ))
    (μ := volume.restrict (Ioo 0 η)) (fun _ => r * (M+M))
  · exact .of_forall fun _ =>
      ((continuous_sin.measurable.const_mul r).mul
        ((hm (extend_open ha _ _)).sub (hm (extend_open ha _ _)))).aestronglyMeasurable
  · refine .of_forall fun δ => .of_forall fun θ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hr]
    exact mul_le_mul (mul_le_of_le_one_right hr.le (abs_sin_le_one θ))
      ((abs_sub _ _).trans (add_le_add (rootCost_bound h.site _ _) (rootCost_bound h.site _ _)))
      (abs_nonneg _) hr.le
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have ht : θ ∈ Ioo 0 (π/2) := ⟨hθ.1,hθ.2.trans_le (hη.2.trans (turn_half hn).2)⟩
    exact ((rootCost_rounded h (by omega : 0 < n) hl hr ht).sub
      (rootCost_reach h ha (capPoint r 0 θ))).const_mul _

theorem edgeCost_eq_front (S : Finset Site → ℝ) (r : ℝ) (A : Set ℂ) (η : ℝ) :
    edgeCost S r A η = r * frontCost S r A (leftReach A) η := by
  rw [frontCost, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun θ => ?_)
  simp only [edgeDensity]
  ring

/-- A one-sided secant upper bound at the original body is enough.
No differentiability of the extended shapes is assumed. -/
theorem edgeCost_le (h : StripEntropy S M) (hn : 2 ≤ n) (hr : 0 < r) (hq : r ≤ q)
    (hη : η ∈ Icc 0 (turn n))
    (hd : ∀ s : ℝ, 0 < s → slope (elongated S (rounded n (side n q r) r)) 0 s ≤ d) :
    edgeCost S r (rounded n (side n q r) r) η ≤ r * (d - stripRate S (2*q)) := by
  let A := rounded n (side n q r) r
  have hp := elongated_concave h (window_rounded n (side n q r) r)
    (open_rounded _ _ _) (convex_rounded _ _ _)
  have ht := rounded_rate h hn hr hq
  rw [edgeCost_eq_front]
  refine mul_le_mul_of_nonneg_left (le_of_tendsto
    (frontCost_limit h hn (side_nonneg hn hq) hr hη) ?_) hr.le
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  have h₁ := hd δ hδ
  have h₂ := le_slope_of_tendsto hp ht (inv_pos.mpr hδ).le
    (show δ⁻¹ < δ⁻¹ + δ by linarith)
  have h₃ := gap_lower h hn (side_nonneg hn hq) hr hη hδ le_rfl (inv_pos.mpr hδ).le
  rw [slope_def_field, sub_zero, div_le_iff₀ hδ] at h₁
  rw [slope_def_field, add_sub_cancel_left, le_div_iff₀ hδ] at h₂
  dsimp only [extensionGap] at h₃
  apply le_of_mul_le_mul_left _ hδ
  linarith only [h₁,h₂,h₃]

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end

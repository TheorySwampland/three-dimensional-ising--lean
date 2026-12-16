module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A concave arm cost F with F(0) = 0 and finite right derivative c has
a subadditivity defect controlled by the *smaller* arm length times a
vanishing modulus. The modulus uses a secant to the right of the two
endpoints, so no differentiability away from zero is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.ConcaveArm

open Filter Set
open scoped Topology

/-- Cost of separating arms of lengths v and w. -/
def defect (F : ℝ → ℝ) (v w : ℝ) : ℝ := F v + F w - F (v + w)

/-- Difference between the initial slope and the secant on [s, 2s], for s > 0. -/
def modulus (F : ℝ → ℝ) (c s : ℝ) : ℝ := c - (F (2 * s) - F s) / s

variable {F : ℝ → ℝ} {c s t v w : ℝ}

theorem defect_comm (F : ℝ → ℝ) (v w : ℝ) : defect F v w = defect F w v := by
  simp only [defect, add_comm]

/-- Moving both endpoints to the right can only decrease a secant slope.
The intervals can overlap. -/
theorem slope_le (hf : ConcaveOn ℝ (Ici 0) F) {a b x y : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hxy : x < y) (hax : a ≤ x) (hby : b ≤ y) :
    slope F x y ≤ slope F a b := by
  have hy := ha.trans (hab.le.trans hby)
  have he : slope F y x ≤ slope F y a :=
    hf.antitoneOn_slope_lt hy ⟨ha, hab.trans_le hby⟩ ⟨ha.trans hax, hxy⟩ hax
  rw [slope_comm F y x, slope_comm F y a] at he
  exact he.trans (hf.antitoneOn_slope_gt ha
    ⟨ha.trans hab.le, hab⟩ ⟨hy, hab.trans_le hby⟩ hby)

private theorem modulus_eq_slope (F : ℝ → ℝ) (c s : ℝ) :
    modulus F c s = c - slope F s (2 * s) := by
  rw [modulus, slope_def_field, two_mul, add_sub_cancel_right]

/-- Concavity gives an increasing modulus on the positive half-line. -/
theorem modulus_monotone (hf : ConcaveOn ℝ (Ici 0) F) (c : ℝ) :
    MonotoneOn (modulus F c) (Ioi 0) := by
  intro s hs t ht hst
  change 0 < s at hs
  change 0 < t at ht
  rw [modulus_eq_slope, modulus_eq_slope]
  exact sub_le_sub_left (slope_le hf hs.le (by linarith) (by linarith)
    hst (by linarith)) _

/-- The modulus is nonnegative when c is the right derivative at zero. -/
theorem modulus_nonneg (hf : ConcaveOn ℝ (Ici 0) F)
    (hc : HasDerivWithinAt F c (Ici 0) 0) (hs : 0 < s) :
    0 ≤ modulus F c s := by
  rw [modulus_eq_slope, sub_nonneg]
  exact (slope_le hf le_rfl hs (by linarith) hs.le (by linarith)).trans
    (hf.slope_le_of_hasDerivWithinAt le_rfl hs.le hs hc)

/-- The secant on [s, 2s] tends to the right derivative by differencing
two secants based at zero. This part uses no concavity. -/
theorem modulus_tendsto (hc : HasDerivWithinAt F c (Ici 0) 0) :
    Tendsto (modulus F c) (𝓝[>] 0) (𝓝 0) := by
  have h₁ : Tendsto (slope F 0) (𝓝[>] 0) (𝓝 c) := by
    simpa only [Ici_sdiff_left] using hasDerivWithinAt_iff_tendsto_slope.mp hc
  have h₂ : Tendsto (fun s : ℝ => 2 * s) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from
        nhdsWithin_le_nhds).const_mul (2 : ℝ)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_pos (by norm_num) (show 0 < s from hs)
  have ht := tendsto_const_nhds (x := c) |>.sub (((h₁.comp h₂).const_mul 2).sub h₁)
  rw [show c - (2 * c - c) = 0 by ring] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsp : 0 < s := hs
  simp only [Function.comp_apply, slope_def_field, sub_zero, modulus]
  field_simp
  ring

/-- The subadditivity defect is the short length times a drop of secant slope. -/
theorem defect_eq (h₀ : F 0 = 0) (hv : 0 < v) (w : ℝ) :
    defect F v w = v * (slope F 0 v - slope F w (w + v)) := by
  rw [defect, slope_def_field, slope_def_field, h₀, sub_zero, sub_zero, add_sub_cancel_left,
    mul_sub, mul_div_cancel₀ _ hv.ne', mul_div_cancel₀ _ hv.ne', add_comm w v]
  ring

/-- The estimate is uniform even when one arm is much shorter than the other. -/
theorem defect_bounds (hf : ConcaveOn ℝ (Ici 0) F) (h₀ : F 0 = 0)
    (hc : HasDerivWithinAt F c (Ici 0) 0) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hvs : v ≤ s) (hws : w ≤ s) :
    0 ≤ defect F v w ∧ defect F v w ≤ v * modulus F c s := by
  rcases hv.eq_or_lt with rfl | hv'
  · simp [defect, h₀]
  have hs : 0 < s := hv'.trans_le hvs
  rw [defect_eq h₀ hv', modulus_eq_slope]
  have hwv : w < w + v := by linarith
  constructor
  · exact mul_nonneg hv (sub_nonneg.mpr (slope_le hf le_rfl hv' hwv hw (by linarith)))
  · exact mul_le_mul_of_nonneg_left (sub_le_sub
      (hf.slope_le_of_hasDerivWithinAt le_rfl hv hv' hc)
      (slope_le hf hw hwv (by linarith) hws (by linarith))) hv

/-- In particular s may be chosen to bound the total length. -/
theorem defect_le_secant (hf : ConcaveOn ℝ (Ici 0) F) (h₀ : F 0 = 0)
    (hc : HasDerivWithinAt F c (Ici 0) 0) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hs : v + w ≤ s) :
    F v + F w - F (v + w) ≤ v * (c - (F (2 * s) - F s) / s) :=
  (defect_bounds hf h₀ hc hv hw (by linarith : v ≤ s) (by linarith)).2

/-- The same modulus can be paired with the shorter arm on either side. -/
theorem defect_le_min (hf : ConcaveOn ℝ (Ici 0) F) (h₀ : F 0 = 0)
    (hc : HasDerivWithinAt F c (Ici 0) 0) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hvs : v ≤ s) (hws : w ≤ s) :
    defect F v w ≤ min v w * modulus F c s := by
  rcases le_total v w with h | h
  · rw [min_eq_left h]
    exact (defect_bounds hf h₀ hc hv hw hvs hws).2
  · rw [min_eq_right h, defect_comm]
    exact (defect_bounds hf h₀ hc hw hv hws hvs).2

end UniqueCFT.ConcaveArm
end

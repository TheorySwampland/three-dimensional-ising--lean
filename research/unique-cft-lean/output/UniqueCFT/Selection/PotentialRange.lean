module

public import UniqueCFT.Selection.PotentialDensity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! Localization of physical tests inside the admissible loop geometry.
Taking the two normalized log-radii near (log 3, 0) gives a positive cap
radius with the required ratio to the inner radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set Real
open scoped ContDiff Topology

/-- The outer, inner and cap radii lie in the allowed open multiplier
interval and the inner-to-cap ratio is strictly between one half and two. -/
def LoopRange (z : ℝ × ℝ) : Prop :=
  exp z.1 ∈ Ioo (1 / 4 : ℝ) 6 ∧ exp z.2 ∈ Ioo (1 / 4 : ℝ) 6 ∧
    (exp z.1 - exp z.2) / 2 ∈ Ioo (1 / 4 : ℝ) 6 ∧
    exp z.2 / ((exp z.1 - exp z.2) / 2) ∈ Ioo (1 / 2 : ℝ) 2

/-- Interior margin around the unperturbed equal inner and cap radii. -/
theorem LoopRange.neighborhood : {z | LoopRange z} ∈ 𝓝 (log 3, (0 : ℝ)) := by
  let x := (log 3, (0 : ℝ))
  let R := fun z : ℝ × ℝ => exp z.2
  let r := fun z : ℝ × ℝ => (exp z.1 - exp z.2) / 2
  have h₀ : ContinuousAt (fun z : ℝ × ℝ => exp z.1) x := by fun_prop
  have h₁ : ContinuousAt R x := by unfold R; fun_prop
  have h₂ : ContinuousAt r x := by unfold r; fun_prop
  have h₃ : ContinuousAt (fun z => R z / r z) x := h₁.div h₂
    (by norm_num [x, r, exp_log])
  have hX := h₀.eventually (isOpen_Ioo.eventually_mem
    (show exp x.1 ∈ Ioo (1 / 4 : ℝ) 6 by norm_num [x, exp_log]))
  have hR := h₁.eventually (isOpen_Ioo.eventually_mem
    (show R x ∈ Ioo (1 / 4 : ℝ) 6 by norm_num [x, R]))
  have hr := h₂.eventually (isOpen_Ioo.eventually_mem
    (show r x ∈ Ioo (1 / 4 : ℝ) 6 by norm_num [x, r, exp_log]))
  have hq := h₃.eventually (isOpen_Ioo.eventually_mem
    (show R x / r x ∈ Ioo (1 / 2 : ℝ) 2 by norm_num [x, R, r, exp_log]))
  exact hX.and (hR.and (hr.and hq))

/-- Recover the positive physical parameters from a pair of absolute
log-radii. Subtracting the same time from both logs does not affect the ratio. -/
theorem LoopRange.physical {x y t : ℝ} (h : LoopRange (x - t, y - t)) :
    ∃ R r : ℝ, 0 < R ∧ 0 < r ∧ exp x = R + 2 * r ∧ exp y = R ∧
      R / r ∈ Ioo (1 / 2 : ℝ) 2 ∧ R / exp t ∈ Ioo (1 / 4 : ℝ) 6 ∧
      r / exp t ∈ Ioo (1 / 4 : ℝ) 6 ∧ (R + 2 * r) / exp t ∈ Ioo (1 / 4 : ℝ) 6 := by
  unfold LoopRange at h
  simp only [exp_sub] at h
  let r := (exp x - exp y) / 2
  have he : (exp x / exp t - exp y / exp t) / 2 = r / exp t := by unfold r; ring
  rw [he, div_div_div_cancel_right₀ (exp_pos t).ne'] at h
  have hr : 0 < r := by
    have hpos : 0 < r / exp t := lt_trans (by norm_num) h.2.2.1.1
    simpa only [zero_mul] using (lt_div_iff₀ (exp_pos t)).mp hpos
  have hx : exp x = exp y + 2 * r := by unfold r; ring
  exact ⟨exp y, r, exp_pos _, hr, hx, rfl, h.2.2.2, h.2.1, h.2.2.1, hx ▸ h.1⟩

/-- A smooth normalized test supported strictly inside the geometric
range for every time center and every auxiliary probability space. -/
theorem PhysicalDensity.exists_loop {a b δ₀ : ℝ} (ha : a < 0) (hb : log 3 < b)
    (hδ₀ : 0 < δ₀) :
    ∃ (φ : ℝ → ℝ) (χ : ℝ × ℝ → ℝ) (B : ℝ), PhysicalDensity φ χ a b B ∧
      ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ χ ∧ tsupport φ ⊆ Ioo (-δ₀) δ₀ ∧
      ∀ t : ℝ, ∀ᵐ z ∂testedRadii a b φ χ t,
        LoopRange ((logRadii z).1 - t, (logRadii z).2 - t) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp LoopRange.neighborhood
  let e := min ε (min δ₀ (min (-a) (b - log 3)))
  have he : 0 < e := lt_min hε (lt_min hδ₀ (lt_min (neg_pos.mpr ha) (sub_pos.mpr hb)))
  let δ := e / 4
  have hδ : 0 < δ := by unfold δ; positivity
  have hle : δ ≤ e := by unfold δ; linarith only [he]
  have hbound : e ≤ ε ∧ e ≤ δ₀ ∧ e ≤ -a ∧ e ≤ b - log 3 := by
    rw [← le_min_iff, ← le_min_iff, ← le_min_iff]
  have hmargin : 2 * δ < ε := by unfold δ; linarith only [hbound.1, he]
  have hlog : 0 < log 3 := Real.log_pos (by norm_num)
  have hlow : a + δ ≤ 0 := by linarith only [hle, hbound.2.2.1]
  have hhigh : log 3 ≤ b - δ := by linarith only [hle, hbound.2.2.2]
  obtain ⟨φ, B, hd, hs, hsupp⟩ := PhysicalDensity.exists_local hδ
    (show log 3 ∈ Icc (a + δ) (b - δ) from ⟨hlow.trans hlog.le, hhigh⟩)
    (show (0 : ℝ) ∈ Icc (a + δ) (b - δ) from ⟨hlow, hlog.le.trans hhigh⟩)
  refine ⟨φ, _, B, hd, hs, labelBump.smooth hs _ _ _ _, hsupp.trans
    (Ioo_subset_Ioo (neg_le_neg (hle.trans hbound.2.1)) (hle.trans hbound.2.1)), ?_⟩
  intro t
  filter_upwards [hd.support t] with z hz
  have hsmall (u : ℝ) (hu : φ u ≠ 0) : |u| < δ :=
    abs_lt.mpr (hsupp (subset_tsupport φ (Function.mem_support.mpr hu)))
  have h₁ := hsmall _ (right_ne_zero_of_mul (left_ne_zero_of_mul hz.1))
  have h₂ := hsmall _ (right_ne_zero_of_mul (right_ne_zero_of_mul hz.1))
  have h₃ := hsmall _ hz.2
  apply hball
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  unfold logRadii
  constructor <;> apply abs_lt.mpr <;> constructor <;>
    linarith only [hmargin, (abs_lt.mp h₁).1, (abs_lt.mp h₁).2, (abs_lt.mp h₂).1,
      (abs_lt.mp h₂).2, (abs_lt.mp h₃).1, (abs_lt.mp h₃).2]

end UniqueCFT.Selection
end

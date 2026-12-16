module

public import UniqueCFT.Geometry.ArcMotion
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Rademacher

/-! Vertical disintegration of an infinitesimal rotation. A point
offset from the old graph by h w enters the rotated graph precisely
when w lies below the local velocity, except at the limiting velocity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.CapGraph

open Set Real Filter MeasureTheory
open scoped Topology

def edge (g : CapGraph) (x : ℝ) : ℂ := Complex.mk x (g.height x)

def offset (g : CapGraph) (x w h : ℝ) : ℂ := Complex.mk x (g.height x + h * w)

def speed (g : CapGraph) (x : ℝ) : ℝ := x + deriv g.height x * g.height x

theorem offset_zero (g : CapGraph) (x w : ℝ) : g.offset x w 0 = g.edge x := by
  simp [offset, edge]

theorem continuous_edge (g : CapGraph) : Continuous g.edge :=
  Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk g.lip.continuous)

theorem continuous_offset (g : CapGraph) (x w : ℝ) : Continuous (g.offset x w) :=
  Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk
    (continuous_const.add (continuous_id.mul continuous_const)))

theorem offset_limit (g : CapGraph) (x w : ℝ) :
    Tendsto (g.offset x w) (𝓝[>] 0) (𝓝 (g.edge x)) := by
  simpa only [offset_zero] using (g.continuous_offset x w).continuousWithinAt
    (x := 0) (s := Ioi 0) |>.tendsto

theorem turn_limit {f : ℝ → ℂ} {z : ℂ} (hf : Tendsto f (𝓝[>] 0) (𝓝 z)) :
    Tendsto (fun h => turn h (f h)) (𝓝[>] 0) (𝓝 z) := by
  have hi : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  simpa only [Function.comp_def, Function.uncurry, id_eq, turn_zero] using
    (continuous_turn.tendsto (0, z)).comp (hi.prodMk_nhds hf)

theorem measurable_speed (g : CapGraph) : Measurable g.speed :=
  measurable_id.add ((measurable_deriv g.height).mul g.lip.continuous.measurable)

theorem speed_bound (g : CapGraph) {x : ℝ} (hx : |x| ≤ g.T / 2) :
    |g.speed x| ≤ 2 * g.T := by
  have hd : |deriv g.height x| ≤ 1 := by
    simpa only [Real.norm_eq_abs, NNReal.coe_one] using
      (norm_deriv_le_of_lipschitz (x₀ := x) g.lip)
  have h := g.height_range hx
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (show 0 ≤ g.height x by linarith [g.pos])]
  linarith only [hx, h.2, mul_le_mul_of_nonneg_right hd (show 0 ≤ g.height x by linarith [g.pos])]

/-- Signed graph height after pulling the displaced point back by −h. -/
def clearance (g : CapGraph) (x w h : ℝ) : ℝ :=
  g.height (turn h (g.offset x w h)).re - (turn h (g.offset x w h)).im

theorem clearance_deriv (g : CapGraph) {x : ℝ} (hx : DifferentiableAt ℝ g.height x) (w : ℝ) :
    HasDerivAt (g.clearance x w) (g.speed x - w) 0 := by
  let y := fun h : ℝ => g.height x + h * w
  have hy : HasDerivAt y w 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const w).const_add (g.height x)
  have hx' : HasDerivAt (fun h => (turn h (g.offset x w h)).re) (g.height x) 0 := by
    simp only [turn_re, offset]
    simpa only [Pi.add_def, Pi.mul_def, y, sin_zero, cos_zero, zero_mul, one_mul, neg_zero, add_zero, zero_add] using
      ((hasDerivAt_cos 0).mul_const x).add ((hasDerivAt_sin 0).mul hy)
  have hy' : HasDerivAt (fun h => (turn h (g.offset x w h)).im) (w - x) 0 := by
    simp only [turn_im, offset]
    simpa only [Pi.sub_def, Pi.mul_def, y, sin_zero, cos_zero, zero_mul, one_mul, neg_zero, zero_add] using
      ((hasDerivAt_cos 0).mul hy).sub ((hasDerivAt_sin 0).mul_const x)
  have hu : HasDerivAt g.height (deriv g.height x) (turn 0 (g.offset x w 0)).re := by
    rw [turn_zero, offset_zero]
    exact hx.hasDerivAt
  have ht := (hu.comp 0 hx').sub hy'
  rw [speed, show x + deriv g.height x * g.height x - w =
    deriv g.height x * g.height x - (w - x) by ring]
  exact ht

theorem clearance_limit (g : CapGraph) {x : ℝ} (hx : DifferentiableAt ℝ g.height x) (w : ℝ) :
    Tendsto (fun h => g.clearance x w h / h) (𝓝[>] 0) (𝓝 (g.speed x - w)) := by
  have he : g.clearance x w 0 = 0 := by rw [clearance, turn_zero, offset_zero]; exact sub_self _
  simpa only [zero_add, he, sub_zero, smul_eq_mul, ← div_eq_inv_mul] using
    (g.clearance_deriv hx w).tendsto_slope_zero_right

end UniqueCFT.Geometry.CapGraph
end

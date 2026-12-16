module

public import UniqueCFT.Analysis.ConcaveArm
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The right derivative at the *starting* point of the shifted interval
cannot replace the later secant in the upper bound for two arms. The
failure persists arbitrarily close to zero, even for an analytic germ. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.ConcaveArm

open Set Filter
open scoped Topology

private theorem derivative_cap {w : ℝ} (hw : w < 1) :
    HasDerivAt (fun x : ℝ => min x 1) 1 w := by
  refine (hasDerivAt_id' w).congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds hw] with x hx using min_eq_left hx.le

/-- At v = w = 3/4, the two arms cross the corner of min(t,1). The two
right derivatives are equal and the defect is one half. -/
theorem cap_counterexample :
    let F : ℝ → ℝ := fun t => min t 1
    let w := (3 : ℝ) / 4
    ConcaveOn ℝ (Ici 0) F ∧ MonotoneOn F (Ici 0) ∧ F 0 = 0 ∧
      HasDerivWithinAt F 1 (Ici 0) 0 ∧ HasDerivWithinAt F 1 (Ici w) w ∧
      defect F w w = 1 / 2 ∧
      w * (derivWithin F (Ici 0) 0 - derivWithin F (Ici w) w) < defect F w w := by
  let F := fun t : ℝ => min t 1
  let w := (3 : ℝ) / 4
  have h₀ : HasDerivWithinAt F 1 (Ici 0) 0 :=
    (derivative_cap zero_lt_one).hasDerivWithinAt
  have hw : HasDerivWithinAt F 1 (Ici w) w :=
    (derivative_cap (show w < 1 by norm_num [w])).hasDerivWithinAt
  have hc : ConcaveOn ℝ (Ici 0) F :=
    (concaveOn_id (convex_Ici _)).inf (concaveOn_const 1 (convex_Ici _))
  have hm : Monotone F := monotone_id.inf monotone_const
  refine ⟨hc, hm.monotoneOn _, by norm_num, h₀, hw, by norm_num [defect], ?_⟩
  change w * (derivWithin F (Ici 0) 0 - derivWithin F (Ici w) w) < defect F w w
  rw [h₀.derivWithin (uniqueDiffWithinAt_Ici _), hw.derivWithin (uniqueDiffWithinAt_Ici _)]
  norm_num [F, w, defect]

/-- A bounded arm cost that agrees with a cubic on [0,1]. -/
def cappedCubic (x : ℝ) : ℝ := 3 * min x 1 - (min x 1) ^ 3

/-- The cubic is increasing and concave up to its horizontal tangent at one.
Keeping it constant beyond that point preserves both properties. -/
theorem cappedCubic_properties :
    ConcaveOn ℝ (Ici 0) cappedCubic ∧ MonotoneOn cappedCubic (Ici 0) ∧
    cappedCubic 0 = 0 := by
  let g := fun t : ℝ => min t 1
  let P := fun t : ℝ => 3 * t - t ^ 3
  have hg : ConcaveOn ℝ (Ici 0) g :=
    (concaveOn_id (convex_Ici _)).inf (concaveOn_const 1 (convex_Ici _))
  have himage : g '' Ici 0 = Icc 0 1 := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨le_min hx zero_le_one, min_le_right _ _⟩
    · exact fun ht => ⟨t, ht.1, min_eq_left ht.2⟩
  have hc : ConcaveOn ℝ (Ici 0) P :=
    (ConcaveOn.smul (by norm_num : (0 : ℝ) ≤ 3) (concaveOn_id (convex_Ici _))).sub
      (convexOn_pow 3)
  have hc' : ConcaveOn ℝ (g '' Ici 0) P := by
    rw [himage]
    exact hc.subset Icc_subset_Ici_self (convex_Icc _ _)
  have hm : MonotoneOn P (Icc 0 1) := by
    intro x hx y hy hxy
    have hs : 0 ≤ 3 - x ^ 2 - x * y - y ^ 2 := by
      nlinarith [mul_le_of_le_one_left hy.1 hx.2, mul_le_of_le_one_left hx.1 hx.2,
        mul_le_of_le_one_left hy.1 hy.2, hx.2, hy.2]
    dsimp only [P]
    linarith only [mul_nonneg (sub_nonneg.mpr hxy) hs]
  have hgm : Monotone g := monotone_id.inf monotone_const
  exact ⟨hc'.comp hg (by rwa [himage]),
    hm.comp (hgm.monotoneOn _) (fun x hx => ⟨le_min hx zero_le_one, min_le_right _ _⟩),
    by norm_num [cappedCubic]⟩

/-- The formula for the right derivative is explicit on the entire left branch. -/
theorem cappedCubic_right_derivative {w : ℝ} (hw : w < 1) :
    HasDerivWithinAt cappedCubic (3 - 3 * w ^ 2) (Ici w) w := by
  have h := derivative_cap hw
  have hd := (h.const_mul 3).sub (h.pow 3)
  simp [min_eq_left hw.le] at hd
  exact hd.hasDerivWithinAt

/-- Every pair of strictly positive lengths with sum at most one violates
the derivative-at-w estimate for this single function. -/
theorem cappedCubic_counterexample {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (hs : v + w ≤ 1) :
    v * (derivWithin cappedCubic (Ici 0) 0 - derivWithin cappedCubic (Ici w) w) <
      defect cappedCubic v w := by
  have hw' : w < 1 := by linarith
  have hv' : v < 1 := by linarith
  rw [(cappedCubic_right_derivative zero_lt_one).derivWithin (uniqueDiffWithinAt_Ici _),
    (cappedCubic_right_derivative hw').derivWithin (uniqueDiffWithinAt_Ici _)]
  simp only [defect, cappedCubic, min_eq_left hs, min_eq_left hw'.le, min_eq_left hv'.le]
  linarith only [show 0 < 3 * v ^ 2 * w by positivity]

end UniqueCFT.ConcaveArm
end

module

public import UniqueCFT.Entropy.Inner.Loss
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp

/-! Angular masks on the physical moving cap. An upper
bound on the angular first moment controls radial loss. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

open Real

/-- Smaller angular distance to the two tips of the right cap. -/
def tipAngle (r : ℝ) (z : ℂ) := arccos (|z.im| / r)

/-- A mask obtained by applying a common weight to the two halves of
the moving cap. -/
def angleMask (w : ℝ → ℝ) (r : ℝ) (z : ℂ) : ℝ := w (tipAngle r z)

variable {ε r : ℝ} {w : ℝ → ℝ}

theorem angleMask_add (w : ℝ → ℝ) (r u : ℝ) (z : ℂ) :
    angleMask w r ((u : ℂ) + z) = angleMask w r z := by
  simp only [angleMask, tipAngle, Complex.add_im, Complex.ofReal_im, zero_add]

theorem measurable_angleMask (hw : Measurable w) :
    Measurable (Function.uncurry (angleMask w)) :=
  hw.comp (continuous_arccos.measurable.comp
    ((continuous_abs.measurable.comp (Complex.measurable_im.comp measurable_snd)).div measurable_fst))

theorem sin_tipAngle (hr : 0 < r) (z : ℂ) :
    sin (tipAngle r z) = chord r z.im / r := by
  rw [tipAngle, sin_arccos, chord, div_pow, sq_abs,
    show 1 - z.im^2 / r^2 = (r^2 - z.im^2) / r^2 by field_simp,
    Real.sqrt_div' _ (sq_nonneg r)]
  rw [Real.sqrt_sq hr.le]

theorem angleMask_valid (hw : Measurable w)
    (hb : ∀ θ, 0 ≤ θ → 0 ≤ w θ ∧ w θ ≤ 1)
    (he : ∀ θ, 0 ≤ θ → θ * (1 - w θ) ≤ ε) :
    Mask (angleMask w) ε := by
  refine ⟨measurable_angleMask hw, fun _ _ => (hb _ (arccos_nonneg _)).1,
    fun _ _ => (hb _ (arccos_nonneg _)).2, ?_⟩
  intro t ht x _
  have hθ : 0 ≤ tipAngle t x := arccos_nonneg _
  rw [← sin_tipAngle ht x]
  exact (mul_le_mul_of_nonneg_right (sin_le hθ)
    (sub_nonneg.mpr (hb _ hθ).2)).trans (he _ hθ)

end UniqueCFT.Entropy.Sweep.Inner
end

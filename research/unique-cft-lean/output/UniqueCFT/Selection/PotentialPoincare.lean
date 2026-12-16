module

public import UniqueCFT.Selection.PotentialSlice
import Mathlib.Tactic.Linarith

/-! A weighted L¹ Poincaré inequality with a one-sided derivative error
on each log-radius slice. The derivative integral is the signed one.
This form applies when the sum of the partial derivatives is controlled
by a single time derivative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set

/-- Reference probability law for two independent uniform log-radius labels. -/
def labelSquare (a b : ℝ) : Measure (ℝ × ℝ) := (uniformLabel a b).prod (uniformLabel a b)

/-- The cost of horizontal motion on a row of the square. -/
def rowCost (a b r : ℝ) (G : ℝ × ℝ → ℝ) (y : ℝ) : ℝ :=
  (b - a) * ((∫ x, G (x, y) ∂uniformLabel a b) + 2 * r)

/-- The cost of vertical motion on a column of the square. -/
def columnCost (a b r : ℝ) (H : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  (b - a) * ((∫ y, H (x, y) ∂uniformLabel a b) + 2 * r)

/-- Integrable partial derivatives along almost every horizontal and
vertical slice. Each partial derivative is bounded below by −r. -/
structure SquareSlope (A G H : ℝ × ℝ → ℝ) (a b r : ℝ) : Prop where
  width : a < b
  nonneg : 0 ≤ r
  integrable : Integrable A (labelSquare a b)
  first : Integrable G (labelSquare a b)
  second : Integrable H (labelSquare a b)
  horizontal : ∀ᵐ y ∂uniformLabel a b,
    SliceSlope (fun x => A (x, y)) (fun x => G (x, y)) a b r
  vertical : ∀ᵐ x ∂uniformLabel a b,
    SliceSlope (fun y => A (x, y)) (fun y => H (x, y)) a b r

variable {A G H χ : ℝ × ℝ → ℝ} {a b r B : ℝ}

/-- Control each line oscillation by its derivative integral and the
allowance for moving backwards. -/
theorem SquareSlope.variation (h : SquareSlope A G H a b r) :
    SquareVariation (uniformLabel a b) A (rowCost a b r G) (columnCost a b r H) a b := by
  have := uniformLabel.probability h.width
  have hg : Integrable G ((uniformLabel a b).prod (uniformLabel a b)) := h.first
  have hh : Integrable H ((uniformLabel a b).prod (uniformLabel a b)) := h.second
  refine ⟨uniformLabel.support _ _, h.integrable, ?_, ?_, ?_, ?_⟩
  · exact (hg.integral_prod_right.add (integrable_const (2 * r))).const_mul (b - a)
  · exact (hh.integral_prod_left.add (integrable_const (2 * r))).const_mul (b - a)
  · exact h.horizontal.mono fun _ hy => hy.oscillation h.width h.nonneg
  · exact h.vertical.mono fun _ hx => hx.oscillation h.width h.nonneg

/-- Integrate the two line costs in their transverse directions. -/
theorem SquareSlope.total (h : SquareSlope A G H a b r) :
    (∫ y, rowCost a b r G y ∂uniformLabel a b) + (∫ x, columnCost a b r H x ∂uniformLabel a b)
      = (b - a) * ((∫ z, G z + H z ∂labelSquare a b) + 4 * r) := by
  have := uniformLabel.probability h.width
  have hg : Integrable G ((uniformLabel a b).prod (uniformLabel a b)) := h.first
  have hh : Integrable H ((uniformLabel a b).prod (uniformLabel a b)) := h.second
  unfold rowCost columnCost labelSquare
  rw [integral_const_mul (b - a), integral_add hg.integral_prod_right (integrable_const _),
    integral_const_mul (b - a), integral_add hh.integral_prod_left (integrable_const _),
    integral_add hg hh, integral_prod_symm _ hg, integral_prod _ hh, integral_const]
  simp only [probReal_univ, one_smul]
  ring

/-- Square-averaged deviation from the reference mean. -/
theorem SquareSlope.deviation (h : SquareSlope A G H a b r) :
    (∫ z, |A z - (∫ w, A w ∂labelSquare a b)| ∂labelSquare a b) ≤
      (b - a) * ((∫ z, G z + H z ∂labelSquare a b) + 4 * r) := by
  have := uniformLabel.probability h.width
  exact h.variation.deviation.trans_eq h.total

/-- A signed density on the square can be used to test the mean,
with an explicit loss proportional to the side length. -/
theorem SquareSlope.weighted (h : SquareSlope A G H a b r)
    (hB : 0 ≤ B) (hc : Integrable χ (labelSquare a b))
    (hn : (∫ z, χ z ∂labelSquare a b) = 1) (hb : ∀ᵐ z ∂labelSquare a b, |χ z| ≤ B) :
    |(∫ z, χ z * A z ∂labelSquare a b) - (∫ z, A z ∂labelSquare a b)| ≤
      B * (b - a) * ((∫ z, G z + H z ∂labelSquare a b) + 4 * r) := by
  have := uniformLabel.probability h.width
  rw [mul_assoc B, ← h.total]
  exact h.variation.weighted hB hc hn hb

end UniqueCFT.Selection
end

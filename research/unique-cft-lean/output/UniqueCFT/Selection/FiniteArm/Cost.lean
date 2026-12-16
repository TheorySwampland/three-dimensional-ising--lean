module

public import UniqueCFT.Selection.FiniteArm.Error

/-!
# Rates for a fixed collection of comparisons

The physical scales of the short edits, the long edits and the cap tail
are held fixed as the pulse step changes. Multipliers such as the factor
two between the disk diameter and radius are included in these scales.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Real

/-- Constants in the short-period and long-cap estimates. -/
structure Costs where
  K : ℝ
  shortScale : ℝ
  longScale : ℝ
  tailScale : ℝ
  nonneg : 0 ≤ K
  short_pos : 0 < shortScale
  long_pos : 0 < longScale
  tail_pos : 0 < tailScale

namespace Costs

variable (P : Costs) {G : ℝ → ℝ} {α B l ε : ℝ}

/-- A common bound for the error on one short cut or the entire short cap. -/
def short (G : ℝ → ℝ) (l ε s : ℝ) :=
  P.K * (l^2/ε) * shifted G (P.shortScale * (ε*l)) s

/-- The long-cap upper bound after the strip rate has been subtracted. -/
def cap (G : ℝ → ℝ) (l ε s : ℝ) :=
  P.K * (Real.sqrt ε * capTail G (P.tailScale * Real.sqrt ε) s +
    (l^2/ε) * shifted G (P.longScale * ε) s)

/-- The step denominator applies only to the short-period cost. -/
def rateError (G : ℝ → ℝ) (l ε s : ℝ) :=
  P.short G l ε s / (2*l) + P.cap G l ε s / 2

def constant (α B : ℝ) :=
  P.K/2 * (shiftCost α P.shortScale * B +
    (tailConstant α P.tailScale B + shiftCost α P.longScale * B))

theorem constant_nonneg (hα : α < 1) (hB : 0 ≤ B) : 0 ≤ P.constant α B := by
  have := P.nonneg
  have := shiftCost_pos α P.shortScale
  have := shiftCost_pos α P.longScale
  have := tailConstant_nonneg hα hB P.tailScale
  unfold constant
  positivity

theorem mean_error (h : Budget α B G) (hα : α < 1/4)
    (hl : 0 < l) (hl' : l ≤ 1) (he : Guard l ε) :
    MeanBound α (P.rateError G l ε) (P.constant α B * l ^ exponent α) := by
  have h₁ := h.short_error hα P.short_pos hl hl' he
  have h₂ := h.tail_error hα P.tail_pos hl he
  have h₃ := h.long_error hα P.long_pos hl hl' he
  have hb := (h₁.add (h₂.add h₃)).scale (div_nonneg P.nonneg (by norm_num : (0 : ℝ) ≤ 2))
  have hε := he.pos
  have hf : P.rateError G l ε = fun s => P.K / 2 *
      ((l/ε) * shifted G (P.shortScale * (ε*l)) s +
       (Real.sqrt ε * capTail G (P.tailScale * Real.sqrt ε) s +
        (l^2/ε) * shifted G (P.longScale * ε) s)) := by
    funext s
    unfold rateError short cap
    field_simp
  rw [hf, constant, mul_assoc (P.K / 2), add_mul, add_mul]
  exact hb

end Costs
end UniqueCFT.Selection.FiniteArm
end

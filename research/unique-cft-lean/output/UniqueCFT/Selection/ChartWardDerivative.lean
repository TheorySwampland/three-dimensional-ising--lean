module

public import UniqueCFT.Selection.ChartWardField
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Derivatives of the polynomial test coefficients. The two derivatives
of the window itself cancel by the vanishing vector field. The other
terms cancel by a separate scalar identity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.ChartWard

open Motion

/-- Variation of a scalar test when both points move. -/
def action (v : Motion) (a : Pair → ℝ) (p : Pair) : ℝ :=
  fderiv ℝ a p (tangent v p)

/-- Explicit derivative of each coefficient along its own motion. -/
def coefficientSlope : Motion → Pair → ℝ
  | translation _, (x, y) => sq x - sq y
  | rotation _ _, _ => 0
  | dilation, (x, y) => 2 * (sq y - sq x)
  | special j, (x, y) => (2 * x j ^ 2 - sq x) - (2 * y j ^ 2 - sq y)

theorem coefficient_derivative (v : Motion) (p : Pair) :
    DifferentiableAt ℝ (coefficient v) p ∧ action v (coefficient v) p = coefficientSlope v p := by
  rcases p with ⟨x, y⟩
  have hx (j : Fin 3) := (hasFDerivAt_apply (𝕜 := ℝ) j x).comp
    (f := Prod.fst) (x, y) hasFDerivAt_fst
  have hy (j : Fin 3) := (hasFDerivAt_apply (𝕜 := ℝ) j y).comp
    (f := Prod.snd) (x, y) hasFDerivAt_snd
  have hxx := (((hx 0).pow 2).add ((hx 1).pow 2)).add ((hx 2).pow 2)
  have hyy := (((hy 0).pow 2).add ((hy 1).pow 2)).add ((hy 2).pow 2)
  unfold action
  cases v with
  | translation i =>
    have hh := (hxx.mul (hy i)).sub (hyy.mul (hx i))
    refine ⟨hh.differentiableAt, ?_⟩
    erw [hh.fderiv]
    fin_cases i <;> simp [tangent, vector, coefficientSlope, sq] <;> ring
  | rotation i j =>
    have hh := (((hx i).mul (hy j)).sub ((hx j).mul (hy i))).const_mul 2
    refine ⟨hh.differentiableAt, ?_⟩
    erw [hh.fderiv]
    by_cases hij : i = j
    · subst j
      simp [tangent, vector, coefficientSlope]
    · simp [tangent, vector, coefficientSlope, hij, Ne.symm hij]
      ring
  | dilation =>
    have hh := hyy.sub hxx
    refine ⟨hh.differentiableAt, ?_⟩
    erw [hh.fderiv]
    simp [tangent, vector, coefficientSlope, sq]
    ring
  | special i =>
    have hh := (hx i).sub (hy i)
    refine ⟨hh.differentiableAt, ?_⟩
    erw [hh.fderiv]
    simp [tangent, vector, coefficientSlope]
    ring

theorem sum_coefficient_derivative (p : Pair) :
    ∑ v ∈ ten, action v (coefficient v) p = 0 := by
  rcases p with ⟨x, y⟩
  simp_rw [fun v => (coefficient_derivative v (x, y)).2]
  simp [sum_ten, coefficientSlope, sq]
  ring

/-- The ten differential terms in the Ward test sum to zero pointwise. -/
theorem sum_action {a : Pair → ℝ} (ha : Differentiable ℝ a) :
    ∑ v ∈ ten, action v (coefficient v * a) = 0 := by
  funext p
  have hprod (v : Motion) : action v (coefficient v * a) p =
      fderiv ℝ a p (coefficient v p • tangent v p) + a p * action v (coefficient v) p := by
    simp [action, fderiv_mul (coefficient_derivative v p).1 (ha p)]
  rw [Finset.sum_apply]
  simp_rw [hprod]
  rw [Finset.sum_add_distrib, ← map_sum, weighted_tangent, ← Finset.mul_sum,
    sum_coefficient_derivative]
  simp

end UniqueCFT.Selection.ChartWard
end

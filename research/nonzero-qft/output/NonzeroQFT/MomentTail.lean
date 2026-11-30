module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Linarith

/-! A tail probability controls the second moment under the Lebowitz fourth-moment bound. -/

public section
noncomputable section
namespace NonzeroQFT

open Filter MeasureTheory

/-- A nonnegative second moment satisfying the Lebowitz fourth-moment inequality
cannot be large if at most one sixth of the probability is outside a fixed radius.
This is the estimate underlying the Paley–Zygmund argument for Ising probes. -/
theorem integral_sq_le_of_fourth_and_tail {X : Type*} [MeasurableSpace X]
    (law : ProbabilityMeasure X) {g : X → ℝ} (hg : Measurable g)
    (h₂ : Integrable (fun x => (g x)^2) law.toMeasure)
    (h₄ : Integrable (fun x => (g x)^4) law.toMeasure)
    (hLebowitz : (∫ x, (g x)^4 ∂law.toMeasure) ≤ 3 * (∫ x, (g x)^2 ∂law.toMeasure)^2)
    {R : ℝ} (hR : 0 ≤ R) (htail : law.toMeasure.real {x | R ≤ |g x|} ≤ 1 / 6) :
    (∫ x, (g x)^2 ∂law.toMeasure) ≤ 4 * R ^ 2 := by
  let V := ∫ x, (g x)^2 ∂law.toMeasure
  change V ≤ 4 * R ^ 2
  by_cases hv : 0 < V
  · let s := {x | R ≤ |g x|}
    have hs : MeasurableSet s := measurableSet_le measurable_const (continuous_abs.measurable.comp hg)
    let tail := s.indicator (fun _ : X => (3 * V / 2))
    have ht : Integrable tail law.toMeasure := (integrable_const _).indicator hs
    have hpoint (x : X) : (g x) ^ 2 ≤ R ^ 2 + (g x) ^ 4 / (6 * V) + tail x := by
      by_cases hx : x ∈ s
      · simp only [tail, Set.indicator_of_mem hx]
        have h : (g x) ^ 2 - 3 * V / 2 ≤ (g x) ^ 4 / (6 * V) := by
          apply (le_div_iff₀ (by positivity)).2
          nlinarith [sq_nonneg ((g x)^2 - 3 * V)]
        linarith [sq_nonneg R]
      · simp only [tail, Set.indicator_of_notMem hx, add_zero]
        have hlt : |g x| < R := lt_of_not_ge hx
        have hsq : (g x)^2 ≤ R^2 := (sq_le_sq).2 (by simpa [abs_of_nonneg hR] using hlt.le)
        linarith [show 0 ≤ (g x)^4 / (6 * V) by positivity]
    have hm := integral_mono h₂ (((integrable_const (R^2)).add (h₄.div_const (6 * V))).add ht)
      hpoint
    change V ≤ ∫ x, R^2 + (g x)^4 / (6 * V) + tail x ∂law.toMeasure at hm
    have hfirst : Integrable (fun x => R^2 + (g x)^4 / (6 * V)) law.toMeasure :=
      (integrable_const _).add (h₄.div_const _)
    rw [integral_add hfirst ht, integral_add (integrable_const (R^2)) (h₄.div_const (6 * V)),
      integral_div, integral_const] at hm
    simp only [probReal_univ, one_smul] at hm
    have heq : (∫ x, tail x ∂law.toMeasure) = law.toMeasure.real s * (3 * V / 2) :=
      integral_indicator_const _ hs
    rw [heq] at hm
    have hfour : (∫ x, (g x)^4 ∂law.toMeasure) / (6 * V) ≤ V / 2 := by
      apply (div_le_iff₀ (by positivity)).2
      change (∫ x, (g x)^4 ∂law.toMeasure) ≤ 3 * V^2 at hLebowitz
      linarith
    have hsix := mul_le_mul_of_nonneg_right htail (show 0 ≤ 3 * V / 2 by positivity)
    change law.toMeasure.real s * (3 * V / 2) ≤ _ at hsix
    linarith
  · exact (le_of_not_gt hv).trans (by positivity)

end NonzeroQFT

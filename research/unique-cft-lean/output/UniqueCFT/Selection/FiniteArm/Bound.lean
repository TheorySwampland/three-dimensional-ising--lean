module

public import UniqueCFT.Selection.FiniteArm.Average

/-!
# Uniform lower bound at every finite relative length

The constants and exponent are chosen before the limiting arm, strip
reading and local budget. The estimate is therefore uniform over a family
of tangent readings admitting the same fixed-step comparisons.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter MeasureTheory Real

/-- The three analytic inputs and the positive-step pulse tables.
The cutoff N is common to all compared profiles. -/
structure Comparison (P : Costs) (α A B D : ℝ) (N : ℕ)
    (F : ℝ → ℝ → ℝ) (i G : ℝ → ℝ) : Prop where
  arms : Arms α F
  strip : MeanBound α (fun s => exp s * i (2 * exp s)) D
  budget : Budget α B G
  steps : ∀ n ≥ N, ∃ ε, Guard (dyadic n) ε ∧ Step P F i G A (dyadic n) ε

variable {α A B D : ℝ} {N : ℕ} {P : Costs} {F : ℝ → ℝ → ℝ} {i G : ℝ → ℝ}

/-- All sufficiently small base-four guards are a sufficient input.
This version chooses the required dyadic step cutoff uniformly. -/
theorem exists_comparison_cutoff {l₀ ε₀ : ℝ} (hl : 0 < l₀) (he : 0 < ε₀) :
    ∃ N : ℕ, ∀ (P : Costs) (α A B D : ℝ) (F : ℝ → ℝ → ℝ) (i G : ℝ → ℝ),
    Arms α F → MeanBound α (fun s => exp s * i (2 * exp s)) D → Budget α B G →
    (∀ n, dyadic n < l₀ → ∀ ε, Guard (dyadic n) ε → ε < ε₀ →
      Step P F i G A (dyadic n) ε) →
    Comparison P α A B D N F i G := by
  obtain ⟨N, h⟩ := eventually_atTop.mp ((dyadic_tendsto.eventually_lt_const hl).and
    (guard_small he))
  refine ⟨N, fun P α A B D F i G hF hi hG hs => ⟨hF,hi,hG,?_⟩⟩
  intro n hn
  obtain ⟨ε,hε⟩ := exists_guard (dyadic_pos n) (dyadic_one n)
  exact ⟨ε,hε,hs n (h n hn).1 ε hε ((h n hn).2 ε hε)⟩

/-- Inequality (8) after integration, keeping the short-arm difference. -/
theorem Comparison.stepBound (h : Comparison P α A B D N F i G)
    (hα : α < 1/4) (hA : 4 ≤ A) :
    StepBound (armMean α F) (stripMean α i) A (3*A/2) (P.constant α B) (exponent α) N := by
  intro n hn
  obtain ⟨ε,hε,hs⟩ := h.steps n hn
  exact hs.average h.arms h.strip h.budget hα (dyadic_pos n) (dyadic_one n) hε hA

/-- Inequality (2). The choice of ν does not depend on a derivative
of the straight arm or even on its existence. -/
theorem uniform_lower (P : Costs) (N : ℕ) (D : ℝ)
    (hα : α < 1/4) (hA : 4 ≤ A) (hB : 0 ≤ B) :
    ∃ ν C : ℝ, 0 < ν ∧ ν < exponent α ∧ 0 < C ∧
      ∀ (F : ℝ → ℝ → ℝ) (i G : ℝ → ℝ), Comparison P α A B D N F i G →
      ∀ v, 0 < v → v < 1 → stripMean α i - C * v ^ ν ≤ armMean α F v := by
  obtain ⟨ν,C,hν,hν',hC,h⟩ := slope_absorption (by positivity : 0 ≤ 3*A/2)
    (P.constant_nonneg (by linarith : α < 1) hB) (exponent_pos hα) A D (by positivity) N
  refine ⟨ν,C,hν,hν',hC,?_⟩
  intro F i G hx
  exact h _ _ hx.strip.upper (fun _ hv => hx.arms.mean_nonneg hx.budget.positive hv)
    (hx.arms.mean_antitone hx.budget.positive) (hx.stepBound hα hA)

/-- A single realization is the degenerate case of the uniform estimate. -/
theorem Comparison.lower (h : Comparison P α A B D N F i G)
    (hα : α < 1/4) (hA : 4 ≤ A) :
    ∃ ν C : ℝ, 0 < ν ∧ ν < exponent α ∧ 0 < C ∧
      ∀ v, 0 < v → v < 1 → stripMean α i - C * v ^ ν ≤ armMean α F v := by
  obtain ⟨ν,C,hν,hν',hC,hu⟩ := uniform_lower P N D hα hA h.budget.bound_nonneg
  exact ⟨ν,C,hν,hν',hC,hu F i G h⟩

end UniqueCFT.Selection.FiniteArm
end

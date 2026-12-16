module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Integrating a nonnegative geometric budget

A summable envelope for the integrals gives almost-everywhere summability
and integrability of the full series. This keeps exceptional radii separate
from the actual upper bound on the average.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open MeasureTheory Filter

theorem integrate_series_ae {μ : Measure ℝ} [SFinite μ]
    {f : ℕ → ℝ → ℝ} {w : ℕ → ℝ} {C : ℝ}
    (hm : ∀ j, Measurable (f j)) (hi : ∀ j, Integrable (f j) μ)
    (hp : ∀ j, ∀ᵐ x ∂μ, 0 ≤ f j x) (hw : ∀ j, (∫ x, f j x ∂μ) ≤ w j) (hs : HasSum w C) :
    (∀ᵐ x ∂μ, Summable fun j => f j x) ∧ Integrable (fun x => ∑' j, f j x) μ ∧
    (∫ x, ∑' j, f j x ∂μ) ≤ C := by
  have hn (j : ℕ) : 0 ≤ ∫ x, f j x ∂μ := integral_nonneg_of_ae (hp j)
  have hsum : Summable fun j => ∫ x, f j x ∂μ :=
    Summable.of_nonneg_of_le hn hw hs.summable
  have hnorm : Summable fun j => ∫ x, ‖f j x‖ ∂μ := by
    refine hsum.congr fun j => integral_congr_ae ?_
    filter_upwards [hp j] with x hx
    exact (Real.norm_of_nonneg hx).symm
  let F (p : ℕ × ℝ) := f p.1 p.2
  have hF : Measurable F := measurable_from_prod_countable_right fun j => hm j
  have hprod : Integrable F (Measure.count.prod μ) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall hi, integrable_count_iff.mpr ?_⟩
    exact hnorm.norm
  have hae : ∀ᵐ x ∂μ, Integrable (fun j => f j x) Measure.count := hprod.prod_left_ae
  refine ⟨hae.mono (fun _ hx => (integrable_count_iff.mp hx).of_norm), ?_,
    hasSum_le hw (hasSum_integral_of_summable_integral_norm hi hnorm) hs⟩
  refine hprod.integral_prod_right.congr ?_
  filter_upwards [hae] with x hx
  simpa only [F, measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul] using
    integral_countable hx

theorem integrate_series {f : ℕ → ℝ → ℝ} {w : ℕ → ℝ} {C : ℝ}
    (hm : ∀ j, Measurable (f j)) (hi : ∀ j, Integrable (f j))
    (hp : ∀ j x, 0 ≤ f j x) (hw : ∀ j, (∫ x, f j x) ≤ w j) (hs : HasSum w C) :
    (∀ᵐ x : ℝ, Summable fun j => f j x) ∧
    Integrable (fun x => ∑' j, f j x) ∧ (∫ x, ∑' j, f j x) ≤ C :=
  integrate_series_ae hm hi (fun j => Eventually.of_forall (hp j)) hw hs

end UniqueCFT.Selection.FiniteArm
end

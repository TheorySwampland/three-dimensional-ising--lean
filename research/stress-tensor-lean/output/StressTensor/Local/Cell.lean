module

public import StressTensor.Local.Integral
public import UniqueCFT.Observation.Telescope
import Mathlib.Tactic.Ring

/-! Reveal the signal one cell at a time, coupling all masks to the
same sample. Covariance with the final report removes centering and
the independent auxiliary report. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local

open MeasureTheory ProbabilityTheory UniqueCFT.Observation
open scoped RealInnerProductSpace

variable {Ω E ι X : Type*} [Fintype Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] [DecidableEq ι]
  (p : Ω → ℝ) (S V U : Ω → E) (Y : Finset ι → X → E)

/-- The prior, signal and displacement stay fixed across every mask.
Only the random report supplied to the score changes. -/
def increment (i : ι) : X → ℝ := averageIncrement (fun A x => score p S V (Y A x)) i

theorem sum_increment :
    ∑ i, increment p S V Y i =
      (fun x => score p S V (Y Finset.univ x)) - fun x => score p S V (Y ∅ x) :=
  sum_averageIncrement _

theorem increment_sub (i : ι) :
    increment p S (V - U) Y i = increment p S V Y i - increment p S U Y i := by
  unfold increment
  rw [← averageIncrement_sub]
  congr 1
  funext A x
  exact score_sub p S V U (Y A x)

theorem increment_add (i : ι) :
    increment p S (V + U) Y i = increment p S V Y i + increment p S U Y i := by
  have he := increment_sub p S (V + U) U Y i
  rw [add_sub_cancel_right] at he
  exact (eq_sub_iff_add_eq.mp he).symm

@[simp] theorem increment_zero (i : ι) : increment p S 0 Y i = 0 := by
  simpa only [sub_self] using increment_sub p S (0 : Ω → E) 0 Y i

theorem increment_smul (t : ℝ) (i : ι) :
    increment p S (t • V) Y i = t • increment p S V Y i := by
  funext x
  simp only [increment, Pi.smul_apply, smul_eq_mul, averageIncrement_apply,
    Fintype.expect_eq_sum_div_card, cellIncrement, Pi.sub_apply, score_smul,
    ← mul_sub, ← Finset.mul_sum, mul_div_assoc]

/-- A linear map on velocities before the cutoff is removed. -/
def incrementMap (i : ι) : (Ω → E) →ₗ[ℝ] X → ℝ where
  toFun V := increment p S V Y i
  map_add' V U := increment_add p S V U Y i
  map_smul' t V := increment_smul p S V Y t i

section
variable [MeasurableSpace X] {ρ : Measure X}

theorem increment_memLp (hY : ∀ A, MemLp (fun x => score p S V (Y A x)) 2 ρ) (i : ι) :
    MemLp (increment p S V Y i) 2 ρ :=
  memLp_averageIncrement hY i

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
include hp h1

theorem covariance_score (F : E → ℝ) (hm : Measurable F)
    (hf : ∀ i, MemLp (fun w => F (w + S i)) 2 (stdGaussian E)) :
    covariance (score p S V) F (reportLaw p S) =
      ∑ i, p i * ∫ w, ⟪V i, w⟫ * F (w + S i) ∂stdGaussian E := by
  have := probability_report p S hp h1
  rw [covariance_eq_sub (score_memLp p S V hp h1) (memLp_report p S hp h1 F hm hf),
    integral_score_zero _ _ _ hp h1, zero_mul, sub_zero]
  exact integral_score_mul _ _ _ hp h1 _ hm hf

variable [IsProbabilityMeasure ρ]

/-- Exact fixed-window response formula, summing all centered cells
against the test of the final report. -/
theorem cell_response
    (hY : ∀ A, MemLp (fun x => score p S V (Y A x)) 2 ρ)
    (hfull : MeasurePreserving (Y Finset.univ) ρ (reportLaw p S))
    (hind : IndepFun (Y ∅) (Y Finset.univ) ρ)
    (F : E → ℝ) (hm : Measurable F)
    (hf : ∀ i, MemLp (fun w => F (w + S i)) 2 (stdGaussian E)) :
    ∑ i, covariance (increment p S V Y i) (F ∘ Y Finset.univ) ρ =
      ∑ i, p i * ∫ w, ⟪V i, w⟫ * F (w + S i) ∂stdGaussian E := by
  have hF := (memLp_report p S hp h1 F hm hf).comp_measurePreserving hfull
  have hs := (continuous_score p S V hp h1).measurable
  have he := covariance_telescope hY hF
  have h0 := (hind.comp hs hm).covariance_eq_zero (hY ∅) hF
  change covariance (fun x => score p S V (Y ∅ x)) (F ∘ Y Finset.univ) ρ = 0 at h0
  rw [h0, zero_add] at he
  rw [← covariance_score p S V hp h1 F hm hf, ← hfull.map_eq,
    covariance_map hs.aestronglyMeasurable hm.aestronglyMeasurable hfull.measurable.aemeasurable]
  exact he.symm

end
end StressTensor.Local
end

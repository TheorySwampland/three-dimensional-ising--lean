module

public import StressTensor.Affine.Law

/-! All-order response of the actual finite experiment, with arbitrary
site coefficients, velocities and gains. Every cell uses the original
joint spin state and the common pair of independent noises. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Observation (averageIncrement_apply cellIncrement)
open UniqueCFT.Entropy (readPattern)
open scoped RealInnerProductSpace

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
    (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)
    (u : Site → Point 2) (γ : Site → ℝ) (label : ↥D → ι)

def increment (i : ι) : Sample D → ℝ :=
  Local.increment (prior ν D) (signal D b) (direction D b u γ) (Y D b label) i

theorem increment_lp (i : ι) : MemLp (increment ν D b u γ label i) 2 (law ν D) :=
  Local.increment_memLp _ _ _ _ (Y_score_lp ν D b u γ label) i

theorem cell_response (F : Space D → ℝ) (hm : Measurable F)
    (hf : ∀ ω, MemLp (fun w => F (w + signal D b ω)) 2 (stdGaussian (Space D))) :
    ∑ i, covariance (increment ν D b u γ label i) (F ∘ Y D b label Finset.univ) (law ν D) =
      ∑ ω, prior ν D ω *
        ∫ w, ⟪direction D b u γ ω, w⟫ * F (w + signal D b ω) ∂stdGaussian (Space D) :=
  Local.cell_response _ _ _ _ (prior_nonneg ν D) (prior_total ν D)
    (Y_score_lp ν D b u γ label) (full_preserving ν D b label)
    (empty_full_independent ν D b label) F hm hf

theorem increment_integral (i : ι) (σ : SpinConfiguration) :
    (∫ w, increment ν D b u γ label i (readPattern (stencil D) σ, w)
      ∂(stdGaussian (Space D)).prod (stdGaussian (Space D))) =
      uncentered ν D b u γ label i σ := by
  let G := (stdGaussian (Space D)).prod (stdGaussian (Space D))
  let L (A : Finset ι) (w : Space D × Space D) :=
    score ν D b u γ (report D b (visible D label A) σ w)
  have hi (A : Finset ι) : Integrable (L A) G := by
    have h := ((score_shift ν D b u γ (select (visible D label A) (rawSignal D b σ) 0)).comp_measurePreserving
      (select_preserving (visible D label A))).integrable (by norm_num)
    simpa only [L, G, report, select_shift, Function.comp_def] using h
  have he (A : Finset ι) : (∫ w, L A w ∂G) = meanScore ν D b u γ (visible D label A) σ :=
    (meanScore_pair ν D b u γ _ σ).symm
  have hex (w : Space D × Space D) :
      increment ν D b u γ label i (readPattern (stencil D) σ, w) =
        (∑ π : UniqueCFT.Observation.Priority ι,
          (L (insert i (π.predecessors i)) w - L (π.predecessors i) w)) /
          Fintype.card (UniqueCFT.Observation.Priority ι) := by
    simp only [increment, Local.increment, averageIncrement_apply, Fintype.expect_eq_sum_div_card,
      cellIncrement, Pi.sub_apply, Y_report, L, score]
  simp only [hex, uncentered, averageIncrement_apply, Fintype.expect_eq_sum_div_card,
    cellIncrement, Pi.sub_apply]
  rw [integral_div, integral_finsetSum]
  · refine congrArg (· / _) (Finset.sum_congr rfl fun π _ => ?_)
    rw [integral_sub (hi _) (hi _), he, he]
  · exact fun π _ => (hi _).sub (hi _)

end StressTensor.Affine
end

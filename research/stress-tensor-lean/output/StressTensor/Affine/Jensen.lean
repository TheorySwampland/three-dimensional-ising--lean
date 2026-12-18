module

public import StressTensor.Affine.Size
public import UniqueCFT.Observation.CellLaw

/-! A pair of reports may use an arbitrary coupling of the Gaussian
noises. Jensen's inequality only needs the one-report laws in each
fiber of the original spin marginal. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Observation (L2Bound finiteLaw finiteLaw_probability integral_finiteLaw
  noiseMean noiseMean_memLp)
open UniqueCFT.Entropy (readPattern)

variable {Ξ : Type*} [MeasurableSpace Ξ] {Γ : Measure Ξ} [IsProbabilityMeasure Γ]
    {ν : CriticalState} {D : Finset Site} {K : ℝ}

theorem noiseMean_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω × Ξ → ℝ}
    (hf : L2Bound (μ.prod Γ) F K) : L2Bound μ (noiseMean Γ F) K := by
  have h := hf.memLp
  have hi := noiseMean_memLp h
  refine L2Bound.of_integral_le hi hf.nonneg (le_trans ?_ hf.integral_le)
  rw [integral_prod _ h.integrable_sq]
  apply integral_mono_ae hi.integrable_sq h.integrable_sq.integral_prod_left
  filter_upwards [(h.integrable (by norm_num)).prod_right_ae, h.integrable_sq.prod_right_ae]
    with σ hσ hiσ
  exact square_mean ((memLp_two_iff_integrable_sq hσ.aestronglyMeasurable).mpr hiσ)

theorem spin_bound {f : SpinConfiguration → ℝ} (hf : SpinLocal D f)
    {F : State D → ℝ} (h : L2Bound (finiteLaw (prior ν D)) F K)
    (he : ∀ σ, f σ = F (readPattern (stencil D) σ)) :
    L2Bound ν.val.toMeasure f K := by
  refine L2Bound.of_integral_le (hf.memLp_two ν.val) h.nonneg ?_
  have hi := h.integral_le
  rw [integral_finiteLaw (prior_nonneg ν D)] at hi
  simp only [he]
  exact (integral_state ν D (fun ω => F ω ^ 2)).trans_le hi

/-- Masked score on a finite pattern and an arbitrary Gaussian pair. -/
def sampleScore (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)
    (u : Site → Point 2) (γ : Site → ℝ) (T : Finset ↥D)
    (σ : State D) (w : Ward.Noise D) : ℝ :=
  score ν D b u γ (select T (w.1 + signal D b σ) w.2)

variable {b c : Site → ℝ} {u : Site → Point 2} {γ : Site → ℝ} {S T : Finset ↥D}

theorem sampleScore_integrable (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)
    (u : Site → Point 2) (γ : Site → ℝ) (T : Finset ↥D) (σ : State D) :
    Integrable (sampleScore ν D b u γ T σ) (Ward.noise D) := by
  have h := ((score_shift ν D b u γ (select T (signal D b σ) 0)).comp_measurePreserving
    (select_preserving T)).integrable (by norm_num)
  unfold sampleScore
  simpa only [Ward.noise, select_shift, Function.comp_def] using h

theorem meanScore_sample (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)
    (u : Site → Point 2) (γ : Site → ℝ) (T : Finset ↥D) (σ : SpinConfiguration) :
    meanScore ν D b u γ T σ =
      ∫ w, sampleScore ν D b u γ T (readPattern (stencil D) σ) w ∂Ward.noise D := by
  simp only [meanScore_pair, report, sampleScore, signal_read]
  rfl

/-- Any coupling with the correct conditional score difference passes
the root mean square estimate to the two noise-integrated scores. -/
theorem meanScore_sub_cost {H : State D × Ξ → ℝ}
    (h : L2Bound ((finiteLaw (prior ν D)).prod Γ) H K)
    (he : ∀ σ : State D, (∫ w, H (σ,w) ∂Γ) =
      ∫ v, sampleScore ν D b u γ S σ v - sampleScore ν D c u γ T σ v ∂Ward.noise D) :
    L2Bound ν.val.toMeasure (meanScore ν D b u γ S - meanScore ν D c u γ T) K := by
  let := finiteLaw_probability (prior_nonneg ν D) (prior_total ν D)
  refine spin_bound ((meanScore_local _ _ _ _ _ _).sub (meanScore_local _ _ _ _ _ _))
    (noiseMean_bound h) ?_
  intro σ
  rw [Pi.sub_apply, meanScore_sample, meanScore_sample, noiseMean, he,
    integral_sub (sampleScore_integrable _ _ _ _ _ _ _) (sampleScore_integrable _ _ _ _ _ _ _)]

theorem meanScore_sub_coupled {F G : State D × Ξ → ℝ}
    (hF : Integrable F ((finiteLaw (prior ν D)).prod Γ))
    (hG : Integrable G ((finiteLaw (prior ν D)).prod Γ))
    (hf : ∀ σ : State D, (∫ w, F (σ,w) ∂Γ) =
      ∫ v, sampleScore ν D b u γ S σ v ∂Ward.noise D)
    (hg : ∀ σ : State D, (∫ w, G (σ,w) ∂Γ) =
      ∫ v, sampleScore ν D c u γ T σ v ∂Ward.noise D)
    (h : L2Bound ((finiteLaw (prior ν D)).prod Γ) (F-G) K) :
    L2Bound ν.val.toMeasure (meanScore ν D b u γ S - meanScore ν D c u γ T) K := by
  let := finiteLaw_probability (prior_nonneg ν D) (prior_total ν D)
  have hj := noiseMean_bound h
  have hj' : L2Bound (finiteLaw (prior ν D)) (noiseMean Γ F - noiseMean Γ G) K := by
    refine hj.congr ?_
    filter_upwards [hF.prod_right_ae, hG.prod_right_ae] with σ hfσ hgσ
    simp only [noiseMean, Pi.sub_apply, integral_sub hfσ hgσ]
  refine spin_bound ((meanScore_local _ _ _ _ _ _).sub (meanScore_local _ _ _ _ _ _)) hj' ?_
  intro σ
  rw [Pi.sub_apply, meanScore_sample, meanScore_sample, Pi.sub_apply, noiseMean, noiseMean, hf, hg]

end StressTensor.Affine
end

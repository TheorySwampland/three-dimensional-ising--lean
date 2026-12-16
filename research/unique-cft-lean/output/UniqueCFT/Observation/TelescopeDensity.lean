module

public import UniqueCFT.Observation.Telescope
public import UniqueCFT.Observation.FiniteDifference.Covariance

/-! Transfer the likelihood covariance from the observation law to the
underlying coupling of the field and the two noise samples. Only the
terminal observation is required to have the unperturbed model law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory ProbabilityTheory Finset

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] {Γ : Measure X} {μ : Measure Ω}
    {u v w F : X → ℝ} {Y : Ω → X} {E : ℝ}

/-- A bounded test on the observation space remains square integrable on
the coupling that supplies all the partially revealed observations. -/
theorem memLp_observation (hu : IsDensity Γ u) (hY : MeasurePreserving Y μ (densityMeasure Γ u))
    (hm : AEMeasurable F Γ) (hF : ∀ᵐ x ∂Γ, |F x| ≤ 1) :
    MemLp (F ∘ Y) 2 μ := by
  have := hu.isProbabilityMeasure
  have ha : densityMeasure Γ u ≪ Γ := withDensity_absolutelyContinuous _ _
  apply MemLp.comp_measurePreserving _ hY
  exact MemLp.of_bound (hm.mono_ac ha).aestronglyMeasurable 1
    (by simp only [Real.norm_eq_abs]; exact ha.ae_le hF)

/-- Identify the full log covariance in the coupling, allowing changes
of either log-likelihood representative on a null set. -/
theorem logCovariance_eq_coupled {G : Ω → ℝ}
    (hu : IsDensity Γ u) (hv : IsDensity Γ v) (hw : IsDensity Γ w)
    (hv' : LogSquareBound Γ u v E) (hw' : LogSquareBound Γ u w E)
    (hm : AEMeasurable F Γ) (hF : ∀ᵐ x ∂Γ, |F x| ≤ 1)
    (hY : MeasurePreserving Y μ (densityMeasure Γ u))
    (hG : G =ᵐ[μ] fun ω => Real.log (v (Y ω)) - Real.log (w (Y ω))) :
    logCovariance Γ u v w F = covariance G (F ∘ Y) μ := by
  have ha : densityMeasure Γ u ≪ Γ := withDensity_absolutelyContinuous _ _
  have h₁ := (hv'.memLp_contrast hw' hu hv hw).aestronglyMeasurable
  have h₂ := (hm.mono_ac ha).aestronglyMeasurable
  rw [logCovariance_eq_covariance hu hv hw hv' hw' hm hF, ← hY.map_eq,
    covariance_map (by rwa [hY.map_eq]) (by rwa [hY.map_eq]) hY.aemeasurable]
  unfold covariance
  rw [integral_congr_ae hG]
  apply integral_congr_ae
  filter_upwards [hG] with ω hω
  simp only [hω, Function.comp_apply]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [IsFiniteMeasure μ]
    {L : Finset ι → Ω → ℝ}

/-- Decompose the full covariance into the boundary term and the exact
average of the single-cell signal changes. No restriction on the laws of
partially revealed observations is implicit in the identity. -/
theorem logCovariance_telescope (hu : IsDensity Γ u) (hv : IsDensity Γ v) (hw : IsDensity Γ w)
    (hv' : LogSquareBound Γ u v E) (hw' : LogSquareBound Γ u w E)
    (hm : AEMeasurable F Γ) (hF : ∀ᵐ x ∂Γ, |F x| ≤ 1)
    (hY : MeasurePreserving Y μ (densityMeasure Γ u)) (hL : ∀ S, MemLp (L S) 2 μ)
    (ht : L univ =ᵐ[μ] fun ω => Real.log (v (Y ω)) - Real.log (w (Y ω))) (h : ℝ) :
    logCovariance Γ u v w F / (2 * h) = covariance (L ∅) (F ∘ Y) μ / (2 * h) +
      ∑ z, covariance (averageIncrement L z) (F ∘ Y) μ / (2 * h) := by
  rw [logCovariance_eq_coupled hu hv hw hv' hw' hm hF hY ht]
  exact covariance_telescope_div hL (memLp_observation hu hY hm hF) h

/-- The finite-difference estimate after exact telescoping, before
localization, small-parameter corrections or decorrelation estimates. -/
theorem likelihood_difference_telescope {B N R h δ : ℝ}
    (hu : IsDensity Γ u) (hv : IsDensity Γ v) (hw : IsDensity Γ w)
    (hv' : LogSquareBound Γ u v (B * N ^ 4 * R * h ^ (1 - δ)))
    (hw' : LogSquareBound Γ u w (B * N ^ 4 * R * h ^ (1 - δ)))
    (hm : AEMeasurable F Γ) (hF : ∀ᵐ x ∂Γ, |F x| ≤ 1)
    (hY : MeasurePreserving Y μ (densityMeasure Γ u)) (hL : ∀ S, MemLp (L S) 2 μ)
    (ht : L univ =ᵐ[μ] fun ω => Real.log (v (Y ω)) - Real.log (w (Y ω))) (hh : 0 < h) :
    |(expectation Γ v F - expectation Γ w F) / (2 * h) -
      (covariance (L ∅) (F ∘ Y) μ / (2 * h) +
      ∑ z, covariance (averageIncrement L z) (F ∘ Y) μ / (2 * h))| ≤
        4 * B ^ 2 * N ^ 8 * R ^ 2 * h ^ (1 - 2 * δ) := by
  rw [← logCovariance_telescope hu hv hw hv' hw' hm hF hY hL ht h]
  exact likelihood_difference_holder hu hv hw hv' hw' hm hF hh

end UniqueCFT.Observation
end

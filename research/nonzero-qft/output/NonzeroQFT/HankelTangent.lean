module

public import NonzeroQFT.HankelPositive
public import NonzeroQFT.HankelBound
public import NonzeroQFT.HankelSpectrum

/-! Discrete spectral representation of polynomial packets of a critical Ising tangent. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory Set OsterwalderSchraderAxiom

/-- The real part of a fixed half-space polynomial's autocorrelation is the power-moment
sequence of a positive measure on `[0,1]` on every nonnegative time mesh. Its imaginary
part vanishes for all nonnegative times. No rotational property of the tangent enters. -/
theorem exists_polynomialPacket_spectrum (ν : CriticalState) (p : NormalizationProbe)
    {a : ℕ → ℝ} {μ : FieldLaw} (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a)
    (hm : ProbeMomentsConverge ν p a μ) (m : FieldMirror) {v : Point 2} (hv : IsForwardNormal m v)
    {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ) (f : (i : Fin k) → Fin (n i) → RealTest)
    (hf : ∀ i j x, m.level x ≤ 0 → f i j x = 0) :
    (∀ t : ℝ, 0 ≤ t → (translatedPolynomialKernel μ m v c f t).im = 0) ∧
      ∀ step : ℝ, 0 ≤ step → ∃ ρ : FiniteMeasure (Icc (0 : ℝ) 1),
        ∀ l : ℕ, (∫ u, (u : ℝ) ^ l ∂ρ.toMeasure) =
          (translatedPolynomialKernel μ m v c f (l * step)).re := by
  have hT := translationInvariantMoments_of_tangent ν p ha hw hm
  have hRP : HasPolynomialMirrorPositivity μ m.level m.reflect := m.tangent_polynomialPositivity ν.property ha.1 hm
  have hI (l : ℕ) (u : Fin l → RealTest) := (hm l u).1
  obtain ⟨B, hB⟩ := exists_bound_translatedPolynomialKernel hT hI m v c f
  refine ⟨fun _ ht => (translatedPolynomialKernel_real_nonnegative μ m hv hT hRP hI c f hf ht).1, ?_⟩
  intro step hstep
  exact (hankelPositive_translatedPolynomialKernel μ m hv hT hRP hI c f hf step hstep).exists_hausdorff_measure
    ⟨B, fun l => (Complex.abs_re_le_norm _).trans (hB (l * step))⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end

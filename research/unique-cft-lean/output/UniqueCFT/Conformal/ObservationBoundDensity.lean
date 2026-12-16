module

public import UniqueCFT.Conformal.ObservationBoundProjection
public import UniqueCFT.Conformal.ObservationBoundReport
public import UniqueCFT.Observation.CellLimitTable

/-! The density input to the masked observation table. The report is
constructed on the original critical spin law times independent noise.
Its characteristic quotient is determined by the actual spatial profiles. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Sampling Tiling
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    {μ : FieldLaw} {kernel : CorrelationKernel} {R Δ : ℝ} {f : RealTest}
    {ι : Type*} {l : Filter ι} {m : ι → ℕ}
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    {P : ∀ n, Grid (mesh n)} {S : ι → Finset Site}
    {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    {ρ : ∀ i, Measure (Y i)} [∀ i, SFinite (ρ i)]
    {Z : ∀ i, Y i → E i} {s : Scale} {N M K : ℕ} {B : ℝ}
    {D : ∀ i, MaskedContrast N M K (SpinConfiguration × Y i)}

/-- Assemble every field of the likelihood input. The remaining
quantitative hypotheses are the two log-change estimates. The full mask
only needs to agree almost everywhere with the signed log contrast. -/
theorem limDensity_of_profiles (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ kernel) (hm : Tendsto m l atTop)
    (hR : 0 < R) (hp : RegularStep Δ f R s.h) (hn : RegularStep Δ f R (-s.h))
    (hS : ∀ᶠ i in l, (P (m i)).Cover R (S i))
    (u₀ uPos uNeg : ∀ i, ↥(S i) → E i) (v : ∀ i, E i)
    (dose : Point 2 → ℝ) (hd : ∀ x, f x ≠ 0 → dose x = s.N ^ (3/2 - Δ))
    (L : ∀ i, E i →ₗᵢ[ℝ] ProfileSpace)
    (hPos : ∀ᶠ i in l, SignalVectors ν p (P (m i)) dose Δ s.h (L i) (uPos i))
    (hNeg : ∀ᶠ i in l, SignalVectors ν p (P (m i)) dose Δ (-s.h) (L i) (uNeg i))
    (hv : ∀ᶠ i in l, TestVector Δ s.N f (L i) (v i))
    (hZ : ∀ᶠ i in l, MeasurePreserving (Z i) (ρ i) (stdGaussian (E i)))
    (hBPos : LimLogSquareBound l (fun i => stdGaussian (E i))
      (fun i => Mixture.density (mass ν (S i)) (Signal.linear (u₀ i) value))
      (fun i => Mixture.density (mass ν (S i)) (Signal.linear (uPos i) value))
      (B * s.N ^ 4 * s.L * s.h ^ (1 - s.δ)))
    (hBNeg : LimLogSquareBound l (fun i => stdGaussian (E i))
      (fun i => Mixture.density (mass ν (S i)) (Signal.linear (u₀ i) value))
      (fun i => Mixture.density (mass ν (S i)) (Signal.linear (uNeg i) value))
      (B * s.N ^ 4 * s.L * s.h ^ (1 - s.δ)))
    (hfull : ∀ᶠ i in l, (D i).full (cube (2 ^ K)) =ᵐ[ν.val.toMeasure.prod (ρ i)]
      fun x => let y := Signal.linear (u₀ i) value (pattern (S i) x.1) + Z i x.2
               Real.log (Mixture.density (mass ν (S i)) (Signal.linear (uPos i) value) y) -
               Real.log (Mixture.density (mass ν (S i)) (Signal.linear (uNeg i) value) y)) :
    MaskedContrast.LimDensity s l (fun i => ν.val.toMeasure.prod (ρ i)) D
      (fun i => stdGaussian (E i))
      (fun i => Mixture.density (mass ν (S i)) (Signal.linear (u₀ i) value))
      (fun i => Mixture.density (mass ν (S i)) (Signal.linear (uPos i) value))
      (fun i => Mixture.density (mass ν (S i)) (Signal.linear (uNeg i) value))
      (fun i y => ⟪v i, y⟫)
      (fun i x => Signal.linear (u₀ i) value (pattern (S i) x.1) + Z i x.2)
      B (observationAttenuation Δ (testVariance f) s.N * cosineVariation Δ μ f s.h) := by
  have hden (u : ∀ i, ↥(S i) → E i) : ∀ᶠ i in l, IsDensity (stdGaussian (E i))
      (Mixture.density (mass ν (S i)) (Signal.linear (u i) value)) :=
    Eventually.of_forall fun i => Mixture.isDensity _ _ (mass_nonneg ν (S i)) (mass_sum ν (S i))
  refine ⟨hden u₀, hden uPos, hden uNeg, hBPos, hBNeg, ?_, ?_, hfull, ?_⟩
  · exact Eventually.of_forall fun _ =>
      (continuous_const.inner continuous_id).measurable.aemeasurable
  · exact hZ.mono fun i hi => measurePreserving_report_of_noise ν (S i) (u₀ i) hi
  · exact tendsto_report_quotient hμ hK hm hR s.N_pos hp hn hS uPos uNeg v dose hd L hPos hNeg hv

end UniqueCFT.Observation.Spin
end

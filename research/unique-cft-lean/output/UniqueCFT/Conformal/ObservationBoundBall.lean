module

public import UniqueCFT.Conformal.ObservationBoundTable
public import UniqueCFT.Conformal.VariationDilation
import UniqueCFT.Lattice.TwoPoint.Full

/-! It suffices to construct the microscopic observation tables for tests
supported in a single Euclidean ball. No estimate uniform in the test or
in the size of its support is needed. -/

@[expose] public section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {Δ R : ℝ}

/-- A finite observation table is required only in the indicated ball.
The radius may be chosen to be 1/8. -/
def CosineObservationTablesInBall (Δ : ℝ) (μ : FieldLaw) (R : ℝ) : Prop :=
  ∀ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) →
    (∀ y ∈ tsupport (f : Point 2 → ℝ), sqLength y < R ^ 2) → ∃ V : ℝ,
      Observation.TableBound Δ (fun N h =>
        observationAttenuation Δ V N * cosineVariation Δ μ f h)

/-- First run the observation argument on the small test. Only the
resulting vanishing sequence is transported by the dilation. -/
theorem CosineObservationTablesInBall.vanishing (ht : CosineObservationTablesInBall Δ μ R)
    (hs : IsScaleCovariant μ Δ) (hR : 0 < R) (hlo : 1/2 < Δ) (hhi : Δ < 1) :
    VanishingCosineVariation Δ μ := by
  apply vanishingCosineVariation_of_sqLength hs hR
  intro f hf hfR
  obtain ⟨V, hV⟩ := ht f hf hfR
  exact (hV.bound (observationAttenuation_one (by linarith : Δ < 3/2) V) hlo).vanishing
    (by linarith) (observationGain_pos hlo hhi)

/-- The ball radius and test do not appear in the final transformation law. -/
theorem CosineObservationTablesInBall.conformal (ht : CosineObservationTablesInBall Δ μ R)
    (hR : 0 < R) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K) :
    IsConformallyCovariant Δ K := by
  obtain ⟨hlo, hhi⟩ := TwoPoint.strict_dimension_bounds (ν := ν) hμ hs hK
  have hw := (ht.vanishing hs hR hlo (by linarith)).smeared hμ
  exact (conformal_iff_higher_even_smeared_time_ward hμ hs hK).mpr
    (fun n _ _ => hw n)

end UniqueCFT

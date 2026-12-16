module

public import UniqueCFT.Conformal.DistributionTest

/-! One compactly supported source and its infinitesimal time-directed
conformal change determine the characteristic Ward identity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D

/-- Vanishing first variation of the real characteristic functional.
The varied test is specified pointwise to retain its Schwartz representative. -/
def CharacteristicTimeWard (Δ : ℝ) (μ : FieldLaw) : Prop :=
  ∀ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) → ∀ g : RealTest,
    (∀ x, g x = timeWardVariation Δ f x) →
      (∫ ω : TemperedField, Real.sin (ω f) * ω g ∂μ.toMeasure) = 0

end UniqueCFT
end

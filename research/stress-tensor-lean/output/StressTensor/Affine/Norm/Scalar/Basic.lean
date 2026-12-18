module

public import StressTensor.Affine.Collision.Weight

/-! Scalar modulation of the report, with an arbitrary bounded
coefficient and an exterior-dependent bounded reweighting of the prior. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Norm.Scalar

open MeasureTheory Filter QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open UniqueCFT.Overlap (varianceScale)

def Bound (ν : CriticalState) (dmax l : ℝ) : Prop :=
  ∀ H : ℝ, 0 < H → ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop,
    ∀ (D : Finset Site) (b : Site → ℝ), (∀ i, b i ^ 2 ≤ dmax / varianceScale ν s) →
    ∀ (x : Site) (T : Finset ↥D) (γ : Site → ℝ),
      (∀ i, |γ i| ≤ H) →
      (∀ i, l * s / 2 ≤ latticeRadius (i - x) → γ i = 0) →
    ∀ {Y : Type*} [MeasurableSpace Y] (ρ : Measure Y) [IsProbabilityMeasure ρ] (U : Y → Space D),
      MeasurePreserving U ρ (outerLaw ν D b (patch D s l x) T) →
    ∀ w : Y → State D → ℝ, Collision.Reweight ν D b s l x U w →
      CoefficientBound ρ (fun a ω => outerPrior ν D b (patch D s l x) (U a) ω * w a ω)
        (innerSignal D b (patch D s l x))
        (fun ω => select (patch D s l x) (direction D b 0 γ ω) 0) C

end StressTensor.Affine.Norm.Scalar
end

module

public import UniqueCFT.Observation.MaskReadout
public import UniqueCFT.Observation.FiniteDifference.ReportBound
import UniqueCFT.Observation.Entropy.Product
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Likelihood changes are independent of the unused coordinates in a
Gaussian report. A finite path may therefore enlarge the endpoint span
to accommodate its intermediate signals. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Mixture

open Filter MeasureTheory ProbabilityTheory

section Projection

variable {E F I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Fintype I]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

/-- Orthogonal projection preserves the observed law even after
reweighting by the input signal density. -/
theorem measurePreserving_readProjection_density
    (V : E →ₗᵢ[ℝ] F) (p : I → ℝ) (U : I → E) :
    MeasurePreserving (readProjection V)
      (densityMeasure (stdGaussian F) (density p (V ∘ U)))
      (densityMeasure (stdGaussian E) (density p U)) :=
  measurePreserving_densityMeasure (measurePreserving_readProjection V)
    (continuous_density p U).measurable.aemeasurable
    (Eventually.of_forall fun y => (density_readProjection V p U y).symm)

end Projection

variable {ι : Type*} {I E F : ι → Type*} [∀ i, Fintype (I i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)]

/-- The two endpoint signals S and T are tested on the same input U.
All three models use the same finite spin law. -/
def SignalChange (l : Filter ι) (p : ∀ i, I i → ℝ) (U S T : ∀ i, I i → E i) (D : ℝ) : Prop :=
  LimL2Bound l (fun i => densityMeasure (stdGaussian (E i)) (density (p i) (U i)))
    (fun i y => Real.log (density (p i) (T i) y) - Real.log (density (p i) (S i) y)) D

namespace SignalChange

variable {l : Filter ι} {p : ∀ i, I i → ℝ} {U S T : ∀ i, I i → E i} {D B : ℝ}

theorem mono (h : SignalChange l p U S T D) (hle : D ≤ B) : SignalChange l p U S T B :=
  LimL2Bound.mono h hle

/-- Apply the change estimate on any realization of the input signal,
in particular on the original pair of masked noises. -/
theorem on_report {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
    {Y : ∀ i, X i → E i} (h : SignalChange l p U S T D)
    (hY : ∀ᶠ i in l, MeasurePreserving (Y i) (μ i)
      (densityMeasure (stdGaussian (E i)) (density (p i) (U i)))) :
    LimL2Bound l μ (fun i x => Real.log (density (p i) (T i) (Y i x)) -
      Real.log (density (p i) (S i) (Y i x))) D :=
  LimL2Bound.comp h hY

variable [∀ i, BorelSpace (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]

/-- Descend from an enlarged finite-dimensional report. Only an isometric
inclusion is needed. A special choice of Gaussian coordinates is unnecessary. -/
theorem of_embedding (V : ∀ i, E i →ₗᵢ[ℝ] F i)
    (h : SignalChange l p (fun i => V i ∘ U i) (fun i => V i ∘ S i)
      (fun i => V i ∘ T i) D) :
    SignalChange l p U S T D := by
  unfold SignalChange at *
  apply LimL2Bound.of_comp _ (Eventually.of_forall fun i =>
    measurePreserving_readProjection_density (V i) (p i) (U i))
  · exact Eventually.of_forall fun i =>
      (((continuous_density (p i) (T i)).measurable.log).sub
        (continuous_density (p i) (S i)).measurable.log).aemeasurable
  · apply h.congr
    refine Eventually.of_forall fun i => Eventually.of_forall fun y => ?_
    simp only [Function.comp_apply, density_readProjection]

end SignalChange
end UniqueCFT.Observation.Mixture
end

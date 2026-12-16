module

public import UniqueCFT.Lattice.Observation.ArrayLaw
public import UniqueCFT.Observation.MaskReadout

/-!
Changing the finite-dimensional realization by an isometric inclusion
does not change the law of the external field. In particular a new ambient
space may be chosen for each cut of the original observations.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gibbs

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open MeasureTheory ProbabilityTheory Real
open scoped Classical RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Overlap Mixture

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    {D I : Finset Site} (U : E →ₗᵢ[ℝ] F)

theorem readProjection_inputLaw (a : ↥I → E) :
    MeasurePreserving (readProjection U) (inputLaw (U ∘ a)) (inputLaw a) := by
  have he : inputSignal (U ∘ a) = U ∘ inputSignal a := by
    funext σ
    simp only [inputSignal, Signal.linear, Function.comp_apply, map_sum, map_smul]
  unfold inputLaw
  rw [he]
  exact measurePreserving_densityMeasure (measurePreserving_readProjection U)
    (continuous_density _ _).aemeasurable
    (Filter.Eventually.of_forall fun y => (density_readProjection U _ _ y).symm)

theorem arrayFieldLaw_inclusion (v : ↥D → E) (a : ↥I → E) :
    arrayFieldLaw (U ∘ v) (U ∘ a) = arrayFieldLaw v a := by
  have he : field id (U ∘ v) = field id v ∘ readProjection U := by
    funext y i
    rw [Function.comp_apply, field_id, field_id, readProjection_inner_right]
    rfl
  have hm := readProjection_inputLaw U a
  unfold arrayFieldLaw
  rw [he, ← Measure.map_map (Measurable.of_eval (measurable_field_id v))
    hm.measurable, hm.map_eq]

end UniqueCFT.Observation.Gibbs
end

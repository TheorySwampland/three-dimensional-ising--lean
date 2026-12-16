module

public import IsingI.LawUnique
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import NonzeroQFT.Hermite
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval

/-! The actual strong-dual Borel structure is countably generated.
The countable family of real Hermite tests separates all fields, and the
sigma-compactness theorem of Ising I makes every closed image Borel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory TopologicalSpace QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (hermiteBasis hermiteExpansion)

/-- Countable observations of a tempered field. -/
def fieldObservations (ω : TemperedField) (n : ℕ) : ℝ := ω (hermiteBasis n)

theorem fieldObservations_continuous : Continuous fieldObservations :=
  continuous_pi fun n => continuous_eval_const (hermiteBasis n)

theorem fieldObservations_injective : Function.Injective fieldObservations := by
  intro ω ψ he
  ext f
  apply HasSum.unique _ (ψ.hasSum (hermiteExpansion f))
  apply (ω.hasSum (hermiteExpansion f)).congr_fun
  intro n
  have h : ω (hermiteBasis n) = ψ (hermiteBasis n) := congrFun he n
  rw [map_smul, map_smul, h]

theorem fieldObservations_measurable_closed {A : Set TemperedField} (ha : IsClosed A) :
    MeasurableSet (fieldObservations '' A) := by
  have hc : IsSigmaCompact A :=
    IsingI.temperedField_sigmaCompactSpace.isSigmaCompact_univ.of_isClosed_subset ha
      (Set.subset_univ _)
  obtain ⟨K, hK, he⟩ := hc.image fieldObservations_continuous
  rw [← he]
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet

theorem fieldObservations_comap :
    (inferInstance : MeasurableSpace TemperedField) =
      MeasurableSpace.comap fieldObservations inferInstance := by
  apply le_antisymm _ fieldObservations_continuous.measurable.comap_le
  rw [BorelSpace.measurable_eq (α := TemperedField), borel_eq_generateFrom_isClosed]
  apply MeasurableSpace.generateFrom_le
  intro A ha
  exact ⟨_, fieldObservations_measurable_closed ha, fieldObservations_injective.preimage_image A⟩

instance field_countablyGenerated : MeasurableSpace.CountablyGenerated TemperedField := by
  change @MeasurableSpace.CountablyGenerated TemperedField inferInstance
  rw [fieldObservations_comap]
  exact MeasurableSpace.CountablyGenerated.comap _

theorem fieldLaw_separable (μ : FieldLaw) : MeasureTheory.IsSeparable μ.toMeasure :=
  inferInstance

end UniqueCFT
end

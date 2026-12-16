module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition
public import NonzeroQFT.Hermite
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import IsingI.LawUnique

/-! Real Hermite coordinates give a continuous injection from field laws
into a metric space. No metrizability of the strong Schwartz dual is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory Set QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (hermiteBasis hermiteExpansion)

/-- Coordinates in the real Hermite basis of test functions. -/
def fieldCoordinate (ω : TemperedField) (n : ℕ) : ℝ := ω (hermiteBasis n)

theorem continuous_fieldCoordinate : Continuous fieldCoordinate :=
  continuous_pi fun n => continuous_eval_const (hermiteBasis n)

theorem injective_fieldCoordinate : Function.Injective fieldCoordinate := by
  intro ω φ h
  ext f
  apply HasSum.unique _ (φ.hasSum (hermiteExpansion f))
  apply (ω.hasSum (hermiteExpansion f)).congr_fun
  intro n
  have he : ω (hermiteBasis n) = φ (hermiteBasis n) := congrFun h n
  rw [map_smul, map_smul, he]

/-- The pushforward determines the original law. Every closed set of fields
is σ-compact by Ising I, so its image is Borel in the coordinate space. -/
theorem law_ext_of_coordinates {μ η : FieldLaw}
    (h : μ.toMeasure.map fieldCoordinate = η.toMeasure.map fieldCoordinate) : μ = η := by
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_generate_finite _ ?_ isPiSystem_isClosed (fun A hA => ?_) (by simp)
  · exact borel_eq_generateFrom_isClosed
  have hc : IsSigmaCompact A :=
    IsingI.temperedField_sigmaCompactSpace.isSigmaCompact_univ.of_isClosed_subset hA (subset_univ _)
  have hm : MeasurableSet (fieldCoordinate '' A) := by
    obtain ⟨K, hK, hcov⟩ := hc.image continuous_fieldCoordinate
    rw [← hcov]
    exact MeasurableSet.iUnion fun n => (hK n).measurableSet
  have he := congrArg (fun ρ : Measure (ℕ → ℝ) => ρ (fieldCoordinate '' A)) h
  simpa only [Measure.map_apply continuous_fieldCoordinate.measurable hm,
    injective_fieldCoordinate.preimage_image] using he

/-- Weak laws on countably many real coordinates. The type alias keeps the
choice of compatible metric local to this space. -/
def LawProfile : Type := ProbabilityMeasure (ℕ → ℝ)

instance : MetricSpace LawProfile :=
  TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure (ℕ → ℝ))

/-- The joint law of all Hermite coefficients of the field. -/
def lawProfile (μ : FieldLaw) : LawProfile := μ.map fieldCoordinate

theorem continuous_lawProfile : Continuous lawProfile :=
  ProbabilityMeasure.continuous_map continuous_fieldCoordinate

theorem injective_lawProfile : Function.Injective lawProfile := by
  intro μ η h
  exact law_ext_of_coordinates (congrArg ProbabilityMeasure.toMeasure
    (show μ.map fieldCoordinate = η.map fieldCoordinate from h))

end UniqueCFT
end

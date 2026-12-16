module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition
import NonzeroQFT.Hermite
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval

/-! Uniqueness of weak field-law limits via the real Hermite coordinates. -/

@[expose] public section
noncomputable section
namespace IsingI

open Filter Topology MeasureTheory Set QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (hermiteBasis hermiteCoeff hermiteExpansion hermiteBasis_growth hermiteCoeff_decay
    unitCube HasSummableSeminormBound cubeSeries continuous_cubeSeries hasSum_cubeSeries)

private def weightedHermite (d n : ℕ) : TemperedField :=
  (1 + (n : ℝ)) ^ d • hermiteCoeff n

private theorem weightedHermite_bound (d : ℕ) :
    HasSummableSeminormBound (weightedHermite d) :=
  hermiteCoeff_decay d

/-- All continuous fields have polynomial growth in Hermite coordinates.
Fixing the degree and allowing the bound to vary gives a continuous image
of a real line times a compact cube, in the strong dual topology. -/
theorem temperedField_sigmaCompactSpace : SigmaCompactSpace TemperedField := by
  let R (d : ℕ) (x : ℝ × unitCube) : TemperedField :=
    x.1 • cubeSeries (weightedHermite d) x.2
  have hR (d : ℕ) : Continuous (R d) :=
    continuous_fst.smul ((continuous_cubeSeries (weightedHermite_bound d)).comp continuous_snd)
  have he : (⋃ d, range (R d)) = univ := by
    apply eq_univ_of_forall
    intro ω
    obtain ⟨C, d, hC, hbound⟩ :=
      hermiteBasis_growth ω.toLinearMap.toSeminorm ω.continuous.norm
    let b (n : ℕ) := (1 + (n : ℝ)) ^ d
    have hb (n : ℕ) : 0 < b n := by unfold b; positivity
    have hunit (n : ℕ) : ω (hermiteBasis n) / (C * b n) ∈ Icc (-1 : ℝ) 1 := by
      apply abs_le.mp
      rw [abs_div, abs_of_pos (mul_pos hC (hb n)), div_le_one (mul_pos hC (hb n))]
      exact hbound n
    let u : unitCube := fun n => ⟨_, hunit n⟩
    refine mem_iUnion.mpr ⟨d, (C, u), ?_⟩
    ext f
    have h₁ := (hasSum_apply (hasSum_cubeSeries (weightedHermite_bound d) u) f).mul_left C
    apply HasSum.unique _ (ω.hasSum (hermiteExpansion f))
    apply h₁.congr_fun
    intro n
    rw [map_smul, smul_eq_mul]
    change hermiteCoeff n f * ω (hermiteBasis n) =
      C * ((ω (hermiteBasis n) / (C * b n)) * (b n * hermiteCoeff n f))
    field_simp [(hb n).ne']
  exact isSigmaCompact_univ_iff.mp (he ▸ isSigmaCompact_iUnion
    (fun d => range (R d)) (fun d => isSigmaCompact_range (hR d)))

/-- Continuous coordinates separate fields by the Hermite expansion. -/
private def fieldCoordinate (ω : TemperedField) (n : ℕ) : ℝ := ω (hermiteBasis n)

private theorem continuous_fieldCoordinate : Continuous fieldCoordinate :=
  continuous_pi fun n => continuous_eval_const (hermiteBasis n)

private theorem injective_fieldCoordinate : Function.Injective fieldCoordinate := by
  intro ω φ heq
  ext f
  apply HasSum.unique _ (φ.hasSum (hermiteExpansion f))
  apply (ω.hasSum (hermiteExpansion f)).congr_fun
  intro n
  have h : ω (hermiteBasis n) = φ (hermiteBasis n) := congrFun heq n
  rw [map_smul, map_smul, h]

/-- A closed set of fields has a Borel image under the coordinate map.
Thus equality of the pushed-forward laws determines the entire Borel law. -/
theorem fieldLaw_t2Space : T2Space FieldLaw := by
  apply T2Space.of_injective_continuous _ (ProbabilityMeasure.continuous_map
    continuous_fieldCoordinate)
  intro μ η h
  have he : Measure.map fieldCoordinate μ.toMeasure = Measure.map fieldCoordinate η.toMeasure :=
    congrArg ProbabilityMeasure.toMeasure h
  apply Subtype.ext
  change μ.toMeasure = η.toMeasure
  refine ext_of_generate_finite _ ?_ isPiSystem_isClosed (fun A hA => ?_) (by simp)
  · rw [BorelSpace.measurable_eq (α := TemperedField), borel_eq_generateFrom_isClosed]
  have hcompact : IsSigmaCompact A :=
    temperedField_sigmaCompactSpace.isSigmaCompact_univ.of_isClosed_subset hA (subset_univ _)
  have hmeas : MeasurableSet (fieldCoordinate '' A) := by
    obtain ⟨K, hK, hcov⟩ := hcompact.image continuous_fieldCoordinate
    rw [← hcov]
    exact MeasurableSet.iUnion fun n => (hK n).measurableSet
  have hA' := congrArg (fun ρ : Measure (ℕ → ℝ) => ρ (fieldCoordinate '' A)) he
  simpa only [Measure.map_apply continuous_fieldCoordinate.measurable hmeas,
    injective_fieldCoordinate.preimage_image] using hA'

/-- A sequence of field laws has at most one weak limit. -/
theorem law_limit_unique {X : ℕ → FieldLaw} {μ η : FieldLaw}
    (hμ : Tendsto X atTop (𝓝 μ)) (hη : Tendsto X atTop (𝓝 η)) : μ = η := by
  have := fieldLaw_t2Space
  exact tendsto_nhds_unique hμ hη

end IsingI
end

module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.MagneticLimit
public import UniqueCFT.Field.Coupling.Shift
import UniqueCFT.Limit.Orbit
import UniqueCFT.Limit.TestChange

/-! The dilation law at any observation center on the actual full-limit
witness. A fixed independent instrument may be included before taking a
first variation. The cancellation takes place at each center separately. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

variable {μ : FieldLaw} {ν : CriticalState} {z : ℝ → NormalizationFactor} {R : WightmanFamily 2}
    {Δ : ℝ}

/-- Stationarity survives the conversion back from an arbitrary variance probe. -/
theorem shift_preserving (hl : IsWeakFieldLimit ν (𝓝[>] 0) id z μ)
    (hn : IsNonzeroLaw μ) (b : Point 2) :
    MeasurePreserving (Coupling.shift b) μ.toMeasure μ.toMeasure := by
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  obtain ⟨c, hc, hs⟩ := exists_full_scaling_limit_of_weak hl hn p
  obtain ⟨a, _, hpos, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let η := μ.map (fun ω => c • ω)
  have hu : MeasurePreserving (fun ω => c • ω) μ.toMeasure η.toMeasure :=
    ⟨(continuous_const_smul _).measurable, rfl⟩
  have hv : MeasurePreserving (fun ω => c⁻¹ • ω) η.toMeasure μ.toMeasure := by
    refine ⟨(continuous_const_smul _).measurable, ?_⟩
    rw [← hu.map_eq, Measure.map_map (continuous_const_smul _).measurable hu.measurable]
    simp only [Function.comp_def, inv_smul_smul₀ hc.ne']
    exact Measure.map_id
  have hm := Coupling.shift_preserving (ν := ν)
    (hs.isSubsequentialScalingLimit (a := a) ⟨hpos, ht⟩) b
  simpa only [Function.comp_def, map_smul, inv_smul_smul₀ hc.ne'] using
    hv.comp (hm.comp hu)

/-- Change of variables for s^Δ σ(s x), with the volume Jacobian included. -/
def weightedZoom (Δ s : ℝ) (hs : 0 < s) : TemperedField →L[ℝ] TemperedField :=
  ((s⁻¹) ^ (Δ - 3))⁻¹ •
    (ContinuousLinearMap.precomp ℝ (dilateTest s⁻¹ (inv_pos.mpr hs)) :
      TemperedField →L[ℝ] TemperedField)

theorem zoom_preserving (h : IsScaleCovariant μ Δ) {s : ℝ} (hs : 0 < s) :
    MeasurePreserving (weightedZoom Δ s hs) μ.toMeasure μ.toMeasure := by
  have hr := inv_pos.mpr hs
  let c := (s⁻¹) ^ (Δ - 3)
  let A : TemperedField →L[ℝ] TemperedField :=
    ContinuousLinearMap.precomp ℝ (dilateTest s⁻¹ hr)
  have hc : c ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have he : μ.toMeasure.map A = μ.toMeasure.map (fun ω => c • ω) :=
    congrArg ProbabilityMeasure.toMeasure (scale_covariant_map h hr)
  refine ⟨(weightedZoom Δ s hs).continuous.measurable, ?_⟩
  change μ.toMeasure.map ((fun ω : TemperedField => c⁻¹ • ω) ∘ A) = _
  rw [← Measure.map_map (continuous_const_smul _).measurable A.continuous.measurable, he,
    Measure.map_map (continuous_const_smul _).measurable (continuous_const_smul _).measurable]
  simp only [Function.comp_def, inv_smul_smul₀ hc]
  exact Measure.map_id

/-- Dilation about b, acting on the random distribution by
s^Δ σ(b+s(x-b)). The order of translations matters. -/
def centeredZoom (Δ : ℝ) (b : Point 2) (s : ℝ) (hs : 0 < s) :
    TemperedField →L[ℝ] TemperedField :=
  (Coupling.shift (-b)).comp ((weightedZoom Δ s hs).comp (Coupling.shift b))

theorem centered_zoom_preserving (h : IsMagneticCFTLimit ν z μ R Δ)
    (b : Point 2) {s : ℝ} (hs : 0 < s) :
    MeasurePreserving (centeredZoom Δ b s hs) μ.toMeasure μ.toMeasure :=
  (shift_preserving h.1.1 h.2.1.nonzero (-b)).comp
    ((zoom_preserving h.2.2.1.1 hs).comp (shift_preserving h.1.1 h.2.1.nonzero b))

/-- A law-valued family around the identity. The value for t ≤ -1 serves
only to make the family total on ℝ. -/
def zoomLaw (μ : FieldLaw) (Δ : ℝ) (b : Point 2) (t : ℝ) : FieldLaw :=
  if hs : 0 < 1 + t then μ.map (centeredZoom Δ b (1 + t) hs) else μ

theorem zoomLaw_eq (h : IsMagneticCFTLimit ν z μ R Δ) (b : Point 2) (t : ℝ) :
    zoomLaw μ Δ b t = μ := by
  unfold zoomLaw
  split
  · rename_i hs
    exact ProbabilityMeasure.toMeasure_injective (centered_zoom_preserving h b hs).map_eq
  · rfl

/-- Any fixed-data observation of the law has zero infinitesimal response
to the weighted scalar strain. This applies to each masked log likelihood,
before integration against any magnetic products. -/
theorem zero_observation (h : IsMagneticCFTLimit ν z μ R Δ) (b : Point 2)
    (F : FieldLaw → ℝ) :
    HasDerivAt (fun t => F (zoomLaw μ Δ b t)) 0 0 := by
  simp only [zoomLaw_eq h]
  exact hasDerivAt_const _ _

/-- Adding the same independent noise and applying any fixed instrument
preserves the cancellation, separately at every choice of base point. -/
theorem zero_observed_score (h : IsMagneticCFTLimit ν z μ R Δ) (b : Point 2)
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] (noise : Measure Ω)
    (observe : TemperedField × Ω → X) (logDensityAt : Measure X → ℝ) :
    HasDerivAt (fun t => logDensityAt
      (((zoomLaw μ Δ b t).toMeasure.prod noise).map observe)) 0 0 :=
  zero_observation h b fun η => logDensityAt ((η.toMeasure.prod noise).map observe)

end StressTensor.Ward
end

module

public import NonzeroQFT.FreeSpin
public import NonzeroQFT.Magnetization
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The first moment of the lattice magnetization vanishes at every positive mesh. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory

/-- The smeared lattice field has an integrable, zero first moment in the critical free state. -/
theorem rawMagnetization_centered (ν : CriticalState) {a : ℝ} (ha : 0 < a) (f : RealTest) :
    Integrable (fun σ => rawMagnetization a σ f) ν.val.toMeasure ∧
      (∫ σ, rawMagnetization a σ f ∂ν.val.toMeasure) = 0 := by
  let W : Site → ℝ := fun x => a ^ 3 * f (latticePoint a x)
  let F : Site → SpinConfiguration → ℝ := fun x σ => W x * spinValue σ x
  have hformula : (fun σ => rawMagnetization a σ f) = fun σ => ∑' x, F x σ := by
    funext σ
    rw [rawMagnetization_apply_eq_tsum ha]
    exact tsum_congr fun x => by simp only [F, W, mul_right_comm]
  have hmeas (x : Site) : Measurable (F x) := by
    have hs : Measurable fun σ : SpinConfiguration => spinValue σ x :=
      (Measurable.of_discrete (f := fun b : Bool => if b then (1 : ℝ) else -1)).comp
        (measurable_pi_apply x)
    exact measurable_const.mul hs
  have hnorm (x : Site) (σ : SpinConfiguration) : ‖F x σ‖ = ‖W x‖ := by
    cases h : σ x <;> simp [F, spinValue, h]
  have hsum : Summable fun x => ‖W x‖ := by
    simpa only [W, norm_mul] using (summable_norm_latticePoint ha f).mul_left ‖a ^ 3‖
  have hint (x : Site) : Integrable (F x) ν.val.toMeasure :=
    (integrable_const ‖W x‖).mono' (hmeas x).aestronglyMeasurable
      (Filter.Eventually.of_forall fun σ => (hnorm x σ).le)
  have hsum_int : Summable fun x => ∫ σ, ‖F x σ‖ ∂ν.val.toMeasure := by
    simpa only [hnorm, integral_const, probReal_univ, one_smul] using hsum
  rw [hformula]
  constructor
  · refine (integrable_const (∑' x, ‖W x‖)).mono' ?_ ?_
    · exact (Measurable.tsum hmeas).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun σ => by
        simpa only [hnorm] using norm_tsum_le_tsum_norm (f := fun x => F x σ)
          (by simpa only [hnorm] using hsum)
  · rw [← integral_tsum_of_summable_integral_norm hint hsum_int]
    simp [F, integral_const_mul, CriticalState.integral_spinValue]

private theorem map_smul_rawMagnetization_centered (ν : CriticalState)
    {a : ℝ} (ha : 0 < a) (c : ℝ) (f : RealTest) :
    let μ := (ν.val.map (fun σ => c • rawMagnetization a σ)).toMeasure
    Integrable (fun ω : TemperedField => ω f) μ ∧ (∫ ω, ω f ∂μ) = 0 := by
  have happ : Measurable fun ω : TemperedField => ω f := (continuous_eval_const f).measurable
  have hscale : Measurable (fun σ => c • rawMagnetization a σ) :=
    (continuous_const_smul c).measurable.comp (isMagnetizationAtMesh ha).2
  obtain ⟨hint, hzero⟩ := rawMagnetization_centered ν ha f
  dsimp only
  rw [ProbabilityMeasure.toMeasure_map]
  constructor
  · apply (integrable_map_measure happ.aestronglyMeasurable hscale.aemeasurable).2
    exact hint.const_mul c
  · rw [integral_map hscale.aemeasurable happ.aestronglyMeasurable]
    change (∫ σ, c * rawMagnetization a σ f ∂ν.val.toMeasure) = 0
    rw [integral_const_mul, hzero, mul_zero]

/-- The field law in deterministic field units is centered at every Schwartz test. -/
theorem rescaledFieldLaw_centered (ν : CriticalState) {a : ℝ} (ha : 0 < a)
    (c : FieldUnit) (f : RealTest) :
    Integrable (fun ω : TemperedField => ω f) (rescaledFieldLaw ν.val a c).toMeasure ∧
      (∫ ω, ω f ∂(rescaledFieldLaw ν.val a c).toMeasure) = 0 :=
  map_smul_rawMagnetization_centered ν ha c f

/-- The field law in probe units is centered at every Schwartz test. -/
theorem probeFieldLaw_centered (ν : CriticalState) (p : NormalizationProbe)
    {a : ℝ} (ha : 0 < a) (f : RealTest) :
    Integrable (fun ω : TemperedField => ω f) (probeFieldLaw ν.val p a).toMeasure ∧
      (∫ ω, ω f ∂(probeFieldLaw ν.val p a).toMeasure) = 0 :=
  map_smul_rawMagnetization_centered ν ha (normalization ν.val p a)⁻¹ f

end ConstructiveQFT.Model.Ising3D.ScalingLimit

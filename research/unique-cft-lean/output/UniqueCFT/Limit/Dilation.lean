module

public import UniqueCFT.Limit.DilationMesh
public import UniqueCFT.Limit.TestChange
public import UniqueCFT.Analysis.Multiplicative
import IsingI.Compose
import IsingI.Comparison
import IsingI.Moments
import IsingI.LawUnique
import NonGaussianQFT.ProbeRescaling
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! The full variance-normalized limit has a scaling dimension. The
finite-mesh identity first gives ratios at all fixed scales. The lattice
pair expansion makes these limits measurable in logarithmic coordinates.
The same ratios determine dilations of the complete law on the strong dual. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory Filter QFTInfra.Foundation
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (spinCorrelation tendsto_fieldLaw_smul)

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {Δ : ℝ}

/-- The lattice weights depend continuously on the log-scale and the
spin-pair expansion is a countable sum at every positive mesh. -/
theorem measurable_normalization_log_scale (ν : CriticalState) (p : NormalizationTest)
    (b : ℝ) (hb : 0 < b) : Measurable (fun t : ℝ => normalization ν p (Real.exp t * b)) := by
  let a := fun t : ℝ => Real.exp t * b
  let w (x : Site) (t : ℝ) := a t ^ 3 * p.test (latticePoint (a t) x)
  have hw (x : Site) : Continuous (w x) := by
    have ha : Continuous a := Real.continuous_exp.mul continuous_const
    exact (ha.pow 3).mul (p.test.continuous.comp
      (show Continuous (fun t => latticePoint (a t) x) from
        continuous_pi fun _ => ha.mul continuous_const))
  let A (z : Site × Site) (t : ℝ) := w z.1 t * w z.2 t * spinCorrelation ν (z.2 - z.1)
  have hs : Measurable (fun t => ∑' z, A z t) :=
    Measurable.tsum (fun z => (((hw z.1).mul (hw z.2)).mul continuous_const).measurable)
  have he : (fun t => normalization ν p (Real.exp t * b)) =
      fun t => Real.sqrt (∑' z, A z t) := by
    funext t
    have hsum : (∑' z, A z t) = normalization ν p (a t) ^ 2 :=
      (IsingI.normalization_sq_hasSum ν p (mul_pos (Real.exp_pos t) hb)).tsum_eq
    rw [hsum, Real.sqrt_sq (show 0 ≤ normalization ν p (a t) from Real.sqrt_nonneg _)]
  rw [he]
  exact hs.sqrt

/-- Before identifying a power, the scale ratio is already determined by
the standard deviation of the dilated test in the limiting field. -/
theorem scale_ratio_limit (hl : IsFullScalingLimit ν p μ) (r : ℝ) (hr : 0 < r) :
    let q := r ^ 3 * Real.sqrt
      (∫ ω : TemperedField, (ω (dilateTest r hr p.test)) ^ 2 ∂μ.toMeasure)
    0 < q ∧ Tendsto (fun a => normalization ν p (r * a) / normalization ν p a)
      (𝓝[>] 0) (𝓝 q) := by
  obtain ⟨hq, ht⟩ := full_normalization_ratio (ν := ν) hl (dilateProbe p r hr)
  refine ⟨mul_pos (pow_pos hr _) hq, (ht.const_mul (r ^ 3)).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [normalization_dilate ν p (show 0 < a from ha) hr, mul_div_assoc]

/-- Every full limit yields a regularly varying lattice standard deviation. -/
theorem exists_scaling_exponent (hl : IsFullScalingLimit ν p μ) :
    ∃ Δ : ℝ, HasScalingExponent ν p Δ := by
  apply exists_rpow_of_positive_scale_ratios _ (measurable_normalization_log_scale ν p)
  intro r hr
  exact ⟨_, scale_ratio_limit (ν := ν) hl r hr⟩

/-- On the whole strong dual, the pushforward under dilation coincides with
rescaling by the factor determined by the lattice exponent and the Jacobian. -/
theorem dilated_law_eq (hl : IsFullScalingLimit ν p μ) (hΔ : HasScalingExponent ν p Δ)
    (r : ℝ) (hr : 0 < r) :
    μ.map (fun ω : TemperedField => ω.comp (dilateTest r hr)) =
      μ.map (fun ω : TemperedField => r ^ (Δ - 3) • ω) := by
  obtain ⟨a, _, hp, hz⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have ha : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz, Eventually.of_forall hp⟩
  have hmul := (tendsto_pos_mul_zero hr).comp ha
  let b := fun j => r * a j
  have hb : IsVanishingMesh b :=
    ⟨fun j => mul_pos hr (hp j), hmul.mono_right nhdsWithin_le_nhds⟩
  have hc := IsingI.continuous_comp_right (dilateTest r hr)
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hl.comp ha) hc
  have hfactor : Tendsto (fun j => normalization ν p (b j) / normalization ν p (a j) / r ^ 3)
      atTop (𝓝 (r ^ (Δ - 3))) := by
    rw [Real.rpow_sub hr, Real.rpow_ofNat]
    exact ((hΔ r hr).comp ha).div_const _
  have hscaled := tendsto_fieldLaw_smul (hl.comp hmul) hfactor
  refine IsingI.law_limit_unique hmap (hscaled.congr' ?_)
  filter_upwards [IsingI.eventually_normalization_pos ν p hb] with j hj
  exact (normalizedFieldLaw_dilate ν p (hp j) hr hj).symm

/-- The equality of laws on the strong dual gives the simultaneous law for
all finite families of real Schwartz tests. -/
theorem scale_covariant_of_exponent (hl : IsFullScalingLimit ν p μ)
    (hΔ : HasScalingExponent ν p Δ) : IsScaleCovariant μ Δ := by
  intro r hr n f
  let T := fun ω : TemperedField => fun i => ω (f i)
  have hc : Continuous T := continuous_pi fun i => continuous_eval_const (f i)
  have h := congrArg (fun ρ : FieldLaw => ρ.toMeasure.map T)
    (dilated_law_eq (ν := ν) hl hΔ r hr)
  simp only [ProbabilityMeasure.toMeasure_map] at h
  rw [Measure.map_map hc.measurable (IsingI.continuous_comp_right _).measurable,
    Measure.map_map hc.measurable (continuous_const_smul _).measurable] at h
  exact h

/-- The same exponent governs the lattice standard-deviation ratio and
the joint dilation law of the full scaling limit. -/
theorem scaling_limit_has_dimension (ν : CriticalState) (p : NormalizationTest)
    (μ : FieldLaw) (hμ : IsFullScalingLimit ν p μ) :
    ∃ Δ : ℝ, HasScalingExponent ν p Δ ∧ IsScaleCovariant μ Δ := by
  obtain ⟨Δ, hΔ⟩ := exists_scaling_exponent (ν := ν) hμ
  exact ⟨Δ, hΔ, scale_covariant_of_exponent (ν := ν) hμ hΔ⟩

end UniqueCFT
end


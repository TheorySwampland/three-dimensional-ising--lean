module

public import UniqueCFT.Lattice.Even.Floor
public import UniqueCFT.Field.CharacteristicCosine
import NonzeroQFT.Magnetization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Probability.Moments.Variance

/-! The bounded cosine observable of the sampled spin field has the same
limit as the exact normalized lattice observation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sampling

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (continuous_rawMagnetization)
open scoped Topology

theorem abs_cosine_sub_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {X Y : Ω → ℝ} (hX : MemLp X 2 ρ) (hY : MemLp Y 2 ρ) :
    |(∫ x, Real.cos (X x) ∂ρ) - ∫ x, Real.cos (Y x) ∂ρ| ≤
      Real.sqrt (∫ x, (X x - Y x) ^ 2 ∂ρ) := by
  have hc {Z : Ω → ℝ} (hZ : MemLp Z 2 ρ) : Integrable (fun x => Real.cos (Z x)) ρ :=
    (integrable_const (1 : ℝ)).mono'
      (Real.continuous_cos.comp_aestronglyMeasurable hZ.aestronglyMeasurable)
      (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hv := variance_nonneg |X - Y| ρ
  rw [variance_eq_sub (hX.sub hY).abs] at hv
  simp only [Pi.pow_apply, Pi.abs_apply, Pi.sub_apply, sq_abs] at hv
  rw [← integral_sub (hc hX) (hc hY)]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono ((hc hX).sub' (hc hY)).abs
      ((hX.sub hY).integrable (by norm_num)).abs (fun x => Real.abs_cos_sub_cos_le _ _)).trans ?_)
  exact Real.le_sqrt_of_sq_le (sub_nonneg.mp hv)

variable {a R : ℝ} {f : RealTest}

theorem readout_memLp (ν : CriticalState) (p : NormalizationTest) (P : Grid a)
    (R : ℝ) (f : RealTest) : MemLp (readout ν p P R f) 2 ν.val.toMeasure := by
  have hb (x) : |f x| ≤ ‖f.toBoundedContinuousFunction‖ :=
    f.toBoundedContinuousFunction.norm_coe_le_norm x
  apply (memLp_two_iff_integrable_sq
    (measurable_readout ν p P R f.continuous.measurable).aestronglyMeasurable).mpr
  simpa only [sq] using
    integrable_readout_mul ν p P P R f.continuous.measurable f.continuous.measurable hb hb

theorem normalized_continuous (ν : CriticalState) (p : NormalizationTest) (ha : 0 < a) :
    Continuous (normalizedMagnetization ν p a) :=
  (continuous_const_smul _).comp (continuous_rawMagnetization ha)

theorem normalized_memLp (ν : CriticalState) (p : NormalizationTest) (ha : 0 < a)
    (f : RealTest) :
    MemLp (fun σ => normalizedMagnetization ν p a σ f) 2 ν.val.toMeasure := by
  have h : Continuous (fun σ => normalizedMagnetization ν p a σ f) :=
    (continuous_eval_const f).comp (normalized_continuous ν p ha)
  exact (memLp_two_iff_integrable_sq h.measurable.aestronglyMeasurable).mpr
    ((h.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))

theorem normalized_cosine (ν : CriticalState) (p : NormalizationTest) (ha : 0 < a)
    (f : RealTest) :
    fieldCosine (normalizedFieldLaw ν p a) f =
      ∫ σ, Real.cos (normalizedMagnetization ν p a σ f) ∂ν.val.toMeasure := by
  rw [fieldCosine_eq_integral, normalizedFieldLaw, ProbabilityMeasure.toMeasure_map]
  exact integral_map (normalized_continuous ν p ha).measurable.aemeasurable
    (Real.continuous_cos.comp (continuous_eval_const f)).measurable.aestronglyMeasurable

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel}

theorem tendsto_readout_cosine (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) (P : ∀ n, Grid (mesh n)) (hR : 0 < R)
    (hf : HasCompactSupport (f : Point 2 → ℝ)) (hs : ∀ x, f x ≠ 0 → ‖x‖ ≤ R) :
    Tendsto (fun n => ∫ σ, Real.cos (readout ν p (P n) R f σ) ∂ν.val.toMeasure)
      atTop (𝓝 (fieldCosine μ f)) := by
  have he := (tendsto_readout_sq_error (ν := ν) hμ hK P hR hf hs).sqrt
  rw [Real.sqrt_zero] at he
  apply (((continuous_fieldCosine f).tendsto μ).comp hμ.2).congr_dist
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) he
  simp only [Function.comp_apply, normalized_cosine ν p (hμ.1.1 n), dist_comm,
    Real.dist_eq]
  exact abs_cosine_sub_le_sqrt (readout_memLp ν p (P n) R f)
    (normalized_memLp ν p (hμ.1.1 n) f)

end UniqueCFT.Sampling
end

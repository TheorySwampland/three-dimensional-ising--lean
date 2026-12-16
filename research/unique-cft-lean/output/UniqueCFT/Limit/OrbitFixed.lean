module

public import UniqueCFT.Limit.Orbit
import UniqueCFT.Limit.Dilation
import UniqueCFT.Analysis.Multiplicative
import IsingI.Compose
import IsingI.Moments
import IsingI.LawUnique
import NonGaussianQFT.ProbeRescaling

/-! Fixed points of the normalized change of mesh. A single tangent fixed
under all positive scales has a scaling dimension. Its variance ratios are
powers along the original sequence, without requiring a full scaling limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (tendsto_fieldLaw_smul)

/-- A law is fixed when every normalized dilation returns that same law. -/
def IsFixedTangent (p : NormalizationTest) (μ : FieldLaw) : Prop :=
  ∀ s : ℝ, ∀ hs : 0 < s, transportLaw p μ s hs = μ

/-- Limiting ratio of standard deviations when a mesh is multiplied by s. -/
def tangentRatio (p : NormalizationTest) (μ : FieldLaw) (s : ℝ) (hs : 0 < s) : ℝ :=
  s ^ 3 * Real.sqrt (∫ ω : TemperedField, (ω (dilateTest s hs p.test)) ^ 2 ∂μ.toMeasure)

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
  {a : ℕ → ℝ} {s t Δ : ℝ}

/-- The identity element acts trivially on actual normalized limits. -/
theorem transportLaw_one (ht : IsSubsequentialScalingLimit ν p a μ) :
    transportLaw p μ 1 one_pos = μ := by
  have h := (transport_const ht one_pos).2
  simp only [one_mul] at h
  exact IsingI.law_limit_unique h ht.2

/-- The group law holds on the space of actual normalized tangents. -/
theorem transportLaw_mul (ht : IsSubsequentialScalingLimit ν p a μ)
    (hs : 0 < s) (hu : 0 < t) :
    transportLaw p (transportLaw p μ t hu) s hs =
      transportLaw p μ (s * t) (mul_pos hs hu) := by
  refine IsingI.law_limit_unique ((transport_const (transport_const ht hu) hs).2) ?_
  simpa only [mul_assoc] using (transport_const ht (mul_pos hs hu)).2

/-- Each scale ratio is positive and determined by the limiting law,
even when the tangent is not fixed by that scale. -/
theorem tangent_ratio_limit (ht : IsSubsequentialScalingLimit ν p a μ) (hs : 0 < s) :
    0 < tangentRatio p μ s hs ∧
      Tendsto (fun j => normalization ν p (s * a j) / normalization ν p (a j))
        atTop (𝓝 (tangentRatio p μ s hs)) := by
  have hv := IsingI.variance_pos (ν := ν) ht (dilateProbe p s hs)
  have hr := IsingI.tendsto_normalization_ratio (ν := ν) ht (dilateProbe p s hs)
  refine ⟨mul_pos (pow_pos hs _) (Real.sqrt_pos.mpr hv), (hr.const_mul (s ^ 3)).congr ?_⟩
  intro j
  rw [normalization_dilate ν p (ht.1.1 j) hs, mul_div_assoc]

/-- Successive changes of lattice spacing multiply standard-deviation
ratios, evaluating the second ratio in the transformed field law. -/
theorem tangentRatio_mul (ht : IsSubsequentialScalingLimit ν p a μ)
    (hs : 0 < s) (hu : 0 < t) :
    tangentRatio p μ (s * t) (mul_pos hs hu) =
      tangentRatio p (transportLaw p μ t hu) s hs * tangentRatio p μ t hu := by
  have hx := transport_const ht hu
  refine tendsto_nhds_unique_of_eventuallyEq (tangent_ratio_limit ht (mul_pos hs hu)).2
    (((tangent_ratio_limit hx hs).2).mul (tangent_ratio_limit ht hu).2) ?_
  filter_upwards [IsingI.eventually_normalization_pos ν p hx.1] with j hj
  rw [mul_assoc, div_mul_div_cancel₀ hj.ne']

/-- The logarithmic parameterization is measurable because it is a
pointwise limit of measurable lattice standard-deviation ratios. -/
theorem measurable_tangentRatio_exp (ht : IsSubsequentialScalingLimit ν p a μ) :
    Measurable (fun t => tangentRatio p μ (Real.exp t) (Real.exp_pos t)) := by
  let F (j : ℕ) (t : ℝ) := normalization ν p (Real.exp t * a j) / normalization ν p (a j)
  have hm (j) : Measurable (F j) :=
    (measurable_normalization_log_scale ν p (a j) (ht.1.1 j)).div_const _
  exact measurable_of_tendsto_metrizable hm
    (tendsto_pi_nhds.mpr fun t => (tangent_ratio_limit ht (Real.exp_pos t)).2)

/-- On a fixed tangent the standard-deviation ratios form a positive
measurable multiplicative character. -/
theorem IsFixedTangent.exists_power (h : IsFixedTangent p μ)
    (ht : IsSubsequentialScalingLimit ν p a μ) :
    ∃ Δ : ℝ, ∀ s : ℝ, ∀ hs : 0 < s, tangentRatio p μ s hs = s ^ Δ := by
  obtain ⟨Δ, hΔ⟩ := exists_exp_of_measurable_mul _ (measurable_tangentRatio_exp ht)
    (fun t => (tangent_ratio_limit ht (Real.exp_pos t)).1) (by
      intro u v
      have hmul := tangentRatio_mul ht (Real.exp_pos u) (Real.exp_pos v)
      rw [h] at hmul
      simpa only [Real.exp_add] using hmul)
  refine ⟨Δ, fun s hs => ?_⟩
  simpa only [Real.exp_log hs, Real.rpow_def_of_pos hs] using hΔ (Real.log s)

/-- On the original sequence, a fixed law satisfies the joint dilation
law with the same exponent as the lattice ratios. -/
theorem IsFixedTangent.exists_dimension (h : IsFixedTangent p μ)
    (ht : IsSubsequentialScalingLimit ν p a μ) :
    ∃ Δ : ℝ, IsScaleCovariant μ Δ ∧ ∀ s : ℝ, 0 < s →
      Tendsto (fun j => normalization ν p (s * a j) / normalization ν p (a j))
        atTop (𝓝 (s ^ Δ)) := by
  obtain ⟨Δ, hΔ⟩ := h.exists_power ht
  have hr (s : ℝ) (hs : 0 < s) : Tendsto
      (fun j => normalization ν p (s * a j) / normalization ν p (a j)) atTop (𝓝 (s ^ Δ)) :=
    hΔ s hs ▸ (tangent_ratio_limit ht hs).2
  refine ⟨Δ, ?_, hr⟩
  intro s hs n f
  have hx := transport_const ht hs
  rw [h] at hx
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht.2
    (IsingI.continuous_comp_right (dilateTest s hs))
  have hfactor : Tendsto (fun j => normalization ν p (s * a j) / normalization ν p (a j) / s ^ 3)
      atTop (𝓝 (s ^ (Δ - 3))) := by
    rw [Real.rpow_sub hs, Real.rpow_ofNat]
    exact (hr s hs).div_const _
  have heq : μ.map (fun ω : TemperedField => ω.comp (dilateTest s hs)) =
      μ.map (fun ω : TemperedField => s ^ (Δ - 3) • ω) := by
    refine IsingI.law_limit_unique hmap ((tendsto_fieldLaw_smul hx.2 hfactor).congr' ?_)
    filter_upwards [IsingI.eventually_normalization_pos ν p hx.1] with j hj
    exact (normalizedFieldLaw_dilate ν p (ht.1.1 j) hs hj).symm
  let T := fun ω : TemperedField => fun i => ω (f i)
  have hc : Continuous T := continuous_pi fun i => continuous_eval_const (f i)
  have he := congrArg (fun ρ : FieldLaw => ρ.toMeasure.map T) heq
  simp only [ProbabilityMeasure.toMeasure_map] at he
  rw [Measure.map_map hc.measurable (IsingI.continuous_comp_right _).measurable,
    Measure.map_map hc.measurable (continuous_const_smul _).measurable] at he
  exact he

/-- Fixed points of normalized dilation are precisely the scale-covariant
laws within the actual tangents at a fixed normalization test. -/
theorem fixed_iff_scale_covariant (ht : IsSubsequentialScalingLimit ν p a μ) :
    IsFixedTangent p μ ↔ ∃ Δ : ℝ, IsScaleCovariant μ Δ := by
  constructor
  · intro h
    obtain ⟨Δ, hΔ, _⟩ := h.exists_dimension ht
    exact ⟨Δ, hΔ⟩
  · rintro ⟨Δ, hΔ⟩ s hs
    exact transportLaw_eq_of_scale_covariant (IsingI.mixed_moments_converge ν p a μ ht).2 hΔ hs

end UniqueCFT
end

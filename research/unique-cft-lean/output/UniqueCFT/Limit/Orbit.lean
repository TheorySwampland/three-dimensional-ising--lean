module

public import UniqueCFT.Limit.Mesh
import UniqueCFT.Field.Law
import UniqueCFT.Field.Scale
import IsingI.Compose
import IsingI.Moments
import NonGaussianQFT.ProbeRescaling

/-! The action of a positive scale on variance-normalized tangents. For a
varying multiplier, first change the mesh by the limiting constant, then
apply stability for relative changes tending to one. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (tendsto_fieldLaw_smul)

/-- Normalize the dilation of the field law by its new standard deviation
at the original probe. For actual tangents this deviation is positive. -/
def transportLaw (p : NormalizationTest) (μ : FieldLaw) (s : ℝ) (hs : 0 < s) : FieldLaw :=
  let v := Real.sqrt (∫ ω : TemperedField, (ω (dilateTest s hs p.test)) ^ 2 ∂μ.toMeasure)
  (μ.map (fun ω : TemperedField => ω.comp (dilateTest s hs))).map (fun ω => v⁻¹ • ω)

variable {ν : CriticalState} {p : NormalizationTest} {a r : ℕ → ℝ} {μ : FieldLaw} {s Δ : ℝ}

/-- A constant change in mesh transports the tangent by a normalized dilation. -/
theorem transport_const (ht : IsSubsequentialScalingLimit ν p a μ) (hs : 0 < s) :
    IsSubsequentialScalingLimit ν p (fun j => s * a j) (transportLaw p μ s hs) := by
  let q := dilateProbe p s hs
  let v := Real.sqrt (∫ ω : TemperedField, (ω q.test)^2 ∂μ.toMeasure)
  have hp : 0 < v := Real.sqrt_pos.mpr (IsingI.variance_pos (ν := ν) ht q)
  have hv := IsingI.tendsto_normalization_ratio (ν := ν) ht q
  have hw := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht.2
    (IsingI.continuous_comp_right (dilateTest s hs))
  have hb := mesh_mul ht.1 (r := fun _ => s) (fun _ => hs) tendsto_const_nhds
  refine ⟨hb, (tendsto_fieldLaw_smul hw (hv.inv₀ hp.ne')).congr' ?_⟩
  filter_upwards [IsingI.eventually_normalization_pos ν p hb,
    IsingI.eventually_normalization_pos ν p ht.1,
    IsingI.eventually_normalization_pos ν q ht.1] with j hj h₁ h₂
  dsimp only [Function.comp_apply] at hj ⊢
  rw [normalizedFieldLaw_dilate ν p (ht.1.1 j) hs hj, normalization_dilate ν p (ht.1.1 j) hs]
  have he : (normalization ν q (a j) / normalization ν p (a j))⁻¹ *
      (s ^ 3 * normalization ν q (a j) / normalization ν p (a j) / s ^ 3) = 1 := by
    field_simp
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map,
    Measure.map_map (continuous_const_smul _).measurable (continuous_const_smul _).measurable,
    Function.comp_def, smul_smul, ← show q = dilateProbe p s hs from rfl, he, one_smul]
  exact Measure.map_id

/-- The transformation law is valid for arbitrary multipliers tending to
a positive constant along the original sequence. -/
theorem transport_limit (ht : IsSubsequentialScalingLimit ν p a μ)
    (hr : ∀ j, 0 < r j) (hs : 0 < s) (h : Tendsto r atTop (𝓝 s)) :
    IsSubsequentialScalingLimit ν p (fun j => r j * a j) (transportLaw p μ s hs) := by
  have hnear : Tendsto (fun j => r j / s) atTop (𝓝 1) := by
    simpa only [div_self hs.ne'] using h.div_const s
  have hlim := transport_nearby (transport_const ht hs) (fun j => div_pos (hr j) hs) hnear
  simpa only [← mul_assoc, div_mul_cancel₀ _ hs.ne'] using hlim

/-- Joint scale covariance at all finite tuples gives equality of the
corresponding laws on the entire Borel strong dual. -/
theorem scale_covariant_map (hμ : IsScaleCovariant μ Δ) (hs : 0 < s) :
    μ.map (fun ω : TemperedField => ω.comp (dilateTest s hs)) =
      μ.map (fun ω : TemperedField => s ^ (Δ - 3) • ω) := by
  apply field_law_ext_of_joint
  intro n f
  have hc : Continuous (fun (ω : TemperedField) i => ω (f i)) :=
    continuous_pi fun i => continuous_eval_const (f i)
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hc.measurable (IsingI.continuous_comp_right _).measurable,
    Measure.map_map hc.measurable (continuous_const_smul _).measurable]
  exact hμ s hs n f

/-- A scale-covariant field with unit probe variance is fixed under the
renormalized dilation action. -/
theorem transportLaw_eq_of_scale_covariant (hv : IsVarianceNormalized p μ)
    (hμ : IsScaleCovariant μ Δ) (hs : 0 < s) : transportLaw p μ s hs = μ := by
  have hp := Real.rpow_pos_of_pos hs (Δ - 3)
  have hsd : Real.sqrt (∫ ω : TemperedField, (ω (dilateTest s hs p.test)) ^ 2 ∂μ.toMeasure) =
      s ^ (Δ - 3) := by
    have hm := mixedMoment_dilation hμ hs (fun _ : Fin 2 => p.test)
    simp only [mixedMoment, Fin.prod_const, hv.2.2, mul_one] at hm
    rw [hm, Real.sqrt_sq hp.le]
  unfold transportLaw
  rw [hsd, scale_covariant_map hμ hs]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map,
    Measure.map_map (continuous_const_smul _).measurable (continuous_const_smul _).measurable,
    Function.comp_def, inv_smul_smul₀ hp.ne']
  exact Measure.map_id

/-- Every bounded displacement of log scale with a limiting displacement
preserves a scale-covariant tangent in the same variance units. -/
theorem transport_fixed (ht : IsSubsequentialScalingLimit ν p a μ)
    (hr : ∀ j, 0 < r j) (hs : 0 < s) (h : Tendsto r atTop (𝓝 s))
    (hμ : IsScaleCovariant μ Δ) :
    IsSubsequentialScalingLimit ν p (fun j => r j * a j) μ := by
  have hl := transport_limit ht hr hs h
  rwa [transportLaw_eq_of_scale_covariant (IsingI.mixed_moments_converge ν p a μ ht).2 hμ hs] at hl

/-- A scale-covariant tangent is unchanged under any sequence of factors
from a compact subset of positive scales. No convergence of factors is needed. -/
theorem transport_fixed_compact (ht : IsSubsequentialScalingLimit ν p a μ)
    {K : Set ℝ} (hK : IsCompact K) (hp : ∀ t ∈ K, 0 < t) (hr : ∀ j, r j ∈ K)
    (hμ : IsScaleCovariant μ Δ) :
    IsSubsequentialScalingLimit ν p (fun j => r j * a j) μ := by
  have he (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) :
      ∃ l : ℕ → ℕ, IsSubsequentialScalingLimit ν p (fun j => r (k (l j)) * a (k (l j))) μ := by
    obtain ⟨s, hs, l, hl, h⟩ := hK.tendsto_subseq (x := r ∘ k) (fun _ => hr _)
    exact ⟨l, transport_fixed (reindex_limit ht (hk.comp hl.tendsto_atTop))
      (r := (r ∘ k) ∘ l) (fun _ => hp _ (hr _)) (hp _ hs) h hμ⟩
  refine ⟨⟨fun j => mul_pos (hp _ (hr j)) (ht.1.1 j), ?_⟩, ?_⟩
  · apply tendsto_of_subseq_tendsto
    intro k hk
    obtain ⟨l, hl⟩ := he k hk
    exact ⟨l, hl.1.2⟩
  · apply tendsto_of_subseq_tendsto
    intro k hk
    obtain ⟨l, hl⟩ := he k hk
    exact ⟨l, hl.2⟩

end UniqueCFT
end

module

public import IsingI.Existence
public import IsingI.Units
public import IsingI.Mesh
public import IsingI.UniversalOS
public import IsingI.Rescale
import PositiveFourth.UnitMoment
import NonzeroQFT.Magnetization

/-! Reconstruction preserves the specified weak limit in its original units.
Reciprocal integer spacings are used only to establish properties of its law. -/

@[expose] public section
noncomputable section
namespace IsingI

open Filter MeasureTheory
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTInfra.WightmanAxiom (WightmanFamily)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (inverseScale IsProbeTangent selectionProbe
  isMagnetizationAtMesh mixedMoment_fieldLaw_smul)

variable {ν : CriticalState} {a : ℕ → ℝ} {μ η : FieldLaw}

/-- The centering of the limiting law is preserved by a change of units. -/
theorem centered_scale (h : ∀ f : RealTest, (∫ ω : TemperedField, ω f ∂η.toMeasure) = 0)
    (c : ℝ) (f : RealTest) :
    (∫ ω : TemperedField, ω f ∂(η.map (fun ω => c • ω)).toMeasure) = 0 := by
  have h₁ : mixedMoment (η.map (fun ω => c • ω)) (fun _ : Fin 1 => f) =
      c ^ 1 * mixedMoment η (fun _ : Fin 1 => f) :=
    mixedMoment_fieldLaw_smul η c (fun _ : Fin 1 => f)
  simpa only [mixedMoment, Fin.prod_univ_one, h, mul_zero] using h₁

/-- Reconstruct the given law once it is identified in variance units. -/
theorem reconstruction_of_selection
    (ht : IsSubsequentialScalingLimit ν selectionTest a η)
    {c : ℝ} (hc : 0 < c) (heq : μ = η.map (fun ω => c • ω)) :
    (∀ f : RealTest, (∫ ω : TemperedField, ω f ∂μ.toMeasure) = 0) ∧
    ∃ R : WightmanFamily 2, IsWightmanReconstruction μ R := by
  obtain ⟨N, _, _, htN⟩ := selection_real_to_inverse ht
  have ht' : IsProbeTangent ν selectionProbe (inverseScale N) η := htN
  obtain ⟨_, he⟩ := euclidean_of_inverseScale ht'
  obtain ⟨T, hT⟩ := reconstruct he.2.1 he.2.2.2 he.2.2.1
  obtain ⟨R, hR, _⟩ := reconstruction_scale hT hc
  rw [heq]
  exact ⟨centered_scale he.2.1 c, R, hR⟩

/-- A₂. Every nonzero weak field limit, for an arbitrary positive deterministic
normalization, has convergent moments on the original sequence and a nonzero
Wightman reconstruction of its own Schwinger distributions. -/
theorem every_subsequential_limit_is_qft (ν : CriticalState) (a : ℕ → ℝ)
    (z : ℝ → NormalizationFactor) (μ : FieldLaw) (ha : IsVanishingMesh a)
    (hw : IsWeakFieldLimit ν atTop a z μ) (hn : IsNonzeroLaw μ) :
    ∃ R : WightmanFamily 2, FieldLimit ν a z μ R := by
  obtain ⟨hlim, η, c, hc, ht, heq⟩ := reduce_units ha hw hn
  obtain ⟨h₀, R, hR⟩ := reconstruction_of_selection ht hc heq
  exact ⟨R, ha, hlim, hn, h₀, hR⟩

/-- Change from any fixed test to the selection test and keep the inverse
multiplier identifying the original law. -/
theorem normalized_to_selection {p : NormalizationTest}
    (h : IsSubsequentialScalingLimit ν p a μ) :
    ∃ (η : FieldLaw) (c : ℝ), 0 < c ∧ IsSubsequentialScalingLimit ν selectionTest a η ∧
      μ = η.map (fun ω => c • ω) := by
  obtain ⟨c, hc, ht⟩ := change_test h selectionTest
  refine ⟨_, c⁻¹, inv_pos.mpr hc, ht, ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map (continuous_const_smul _).measurable (continuous_const_smul _).measurable]
  simp only [Function.comp_def, inv_smul_smul₀ hc.ne']
  exact Measure.map_id.symm

/-- The variance-normalized statement follows without a nonzero assumption. -/
theorem every_subsequential_limit_is_qft_normalized (ν : CriticalState)
    (p : NormalizationTest) (a : ℕ → ℝ) (μ : FieldLaw) (h : IsSubsequentialScalingLimit ν p a μ) :
    ∃ R : WightmanFamily 2, IsQFTLimit ν p a μ R := by
  obtain ⟨η, c, hc, ht, heq⟩ := normalized_to_selection h
  obtain ⟨_, R, hR⟩ := reconstruction_of_selection ht hc heq
  obtain ⟨hm, hv⟩ := mixed_moments_converge ν p a μ h
  exact ⟨R, h, (eventually_normalization_pos ν p h.1).mono
    (fun j hj => ⟨isMagnetizationAtMesh (h.1.1 j), hj⟩), hm, hv, hR⟩

end IsingI
end

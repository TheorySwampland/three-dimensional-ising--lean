module

public import IsingI.Definition
public import IsingI.Units
public import IsingI.ScaleWitness
public import IsingI.Rescale
import NonzeroQFT.Magnetization

/-! Relate the general conclusions and the variance-normalized statements.
The two reductions differ. An existence witness must support every
normalization test on one mesh. A prescribed variance limit must itself
meet the nonzero premise of the general assertion. -/

@[expose] public section
noncomputable section
namespace IsingI

open Filter MeasureTheory
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTInfra.WightmanAxiom (WightmanFamily)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (isMagnetizationAtMesh)

variable {ν : CriticalState} {a : ℕ → ℝ} {z : ℝ → NormalizationFactor}
  {p : NormalizationTest} {μ : FieldLaw} {R : WightmanFamily 2}

/-- Select once from an arbitrary vanishing mesh. The index map is
independent of the test, which may be chosen after the extraction. -/
theorem exists_common_variance_subsequence (ν : CriticalState) (a : ℕ → ℝ)
    (ha : IsVanishingMesh a) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ IsVanishingMesh (a ∘ k) ∧
      ∀ p : NormalizationTest, ∃ η : FieldLaw, IsSubsequentialScalingLimit ν p (a ∘ k) η := by
  obtain ⟨k, ρ, hk, ht⟩ := exists_weakly_convergent_subsequence ν selectionTest a ha
  refine ⟨k, hk, ht.1, fun q => ?_⟩
  obtain ⟨u, _, hu⟩ := change_test (ν := ν) ht q
  exact ⟨_, hu⟩

/-- A common mesh for every test, before imposing any field-theory conclusions. -/
theorem exists_common_variance_mesh :
    ∃ (ν : CriticalState) (a : ℕ → ℝ), IsVanishingMesh a ∧
      ∀ p : NormalizationTest, ∃ η : FieldLaw, IsSubsequentialScalingLimit ν p a η := by
  obtain ⟨ν⟩ := ConstructiveQFT.Model.Ising3D.ScalingLimit.criticalState_nonempty
  obtain ⟨a, _, hp, ha⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨k, _, hm, h⟩ := exists_common_variance_subsequence ν a ⟨hp,ha⟩
  exact ⟨ν, a ∘ k, hm, h⟩

/-- Every prescribed probe limit has positive variance at its own test.
Where normalization vanishes off the tail we extend the multiplier by one. -/
theorem variance_as_weak_limit (ht : IsSubsequentialScalingLimit ν p a μ) :
    IsNonzeroLaw μ ∧ ∃ u : ℝ → NormalizationFactor, IsWeakFieldLimit ν atTop a u μ := by
  let u : ℝ → NormalizationFactor := fun s =>
    if hp : 0 < normalization ν p s then ⟨_, inv_pos.mpr hp⟩ else ⟨1, one_pos⟩
  constructor
  · have h := (mixed_moments_converge ν p a μ ht).2.2.2
    intro he
    simp [he] at h
  refine ⟨u, Eventually.of_forall (fun j => isMagnetizationAtMesh (ht.1.1 j)), ht.2.congr' ?_⟩
  filter_upwards [eventually_normalization_pos ν p ht.1] with j hj
  simp only [Function.comp_apply, u, dite_eq_left hj]
  rfl

/-- The moments and eventual positivity in the comparator follow from
variance-normalized weak convergence on the same mesh. -/
theorem variance_qft (ht : IsSubsequentialScalingLimit ν p a μ)
    (hr : IsWightmanReconstruction μ R) : IsQFTLimit ν p a μ R := by
  obtain ⟨hm, hv⟩ := mixed_moments_converge ν p a μ ht
  exact ⟨ht, (eventually_normalization_pos ν p ht.1).mono
    (fun j hj => ⟨isMagnetizationAtMesh (ht.1.1 j), hj⟩), hm, hv, hr⟩

/-- A₁ in arbitrary units gives a common sequence for every variance
normalization. A single positive constant rescales this field, and the
same constant to the power n rescales each Wightman distribution. -/
theorem FieldLimit.variance_units (h : FieldLimit ν a z μ R) (p : NormalizationTest) :
    ∃ (u : ℝ) (T : WightmanFamily 2), 0 < u ∧
      IsQFTLimit ν p a (μ.map (fun ω => u • ω)) T ∧
      ∀ n f, T.W n f = (u : ℂ) ^ n * R.W n f := by
  obtain ⟨_, η, c, hc, ht, heq⟩ := reduce_units_for h.mesh h.convergence.1 h.nonzero p
  have he : μ.map (fun ω => c⁻¹ • ω) = η := by
    rw [heq]
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (continuous_const_smul _).measurable (continuous_const_smul _).measurable]
    simp only [Function.comp_def, inv_smul_smul₀ hc.ne']
    exact Measure.map_id
  obtain ⟨T, hT, hW⟩ := reconstruction_scale h.reconstruction (inv_pos.mpr hc)
  refine ⟨_, T, inv_pos.mpr hc, variance_qft ?_ hT, hW⟩
  rwa [he]

/-- B₁ retains both fourth-order witnesses in each of the above units. -/
theorem NonGaussianLimit.variance_units (h : NonGaussianLimit ν a z μ R)
    (p : NormalizationTest) :
    ∃ (u : ℝ) (T : WightmanFamily 2), 0 < u ∧
      IsNonGaussianQFTLimit ν p a (μ.map (fun ω => u • ω)) T ∧
      ∀ n f, T.W n f = (u : ℂ) ^ n * R.W n f := by
  obtain ⟨u, T, hu, hq, hW⟩ := h.toFieldLimit.variance_units p
  exact ⟨u, T, hu, ⟨hq, marginal_scale h.marginal hu, negative_scale h.negative hu,
    truncated_scale h.truncated hu hW⟩, hW⟩

end IsingI
end

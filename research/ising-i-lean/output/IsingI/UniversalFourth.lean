module

public import IsingI.NonGaussian
public import IsingI.Universal
public import IsingI.ScaleWitness
public import IsingI.AllScales

/-! The all-scale input needed for strict fourth cumulants. The reconstructed
Wightman family may be any reconstruction of the given law. -/

@[expose] public section
noncomputable section
namespace IsingI

open Filter MeasureTheory
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTInfra.WightmanAxiom (WightmanFamily)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (inverseScale IsProbeTangent selectionProbe)

variable {ν : CriticalState} {a : ℕ → ℝ} {z : ℝ → NormalizationFactor}
  {μ η : FieldLaw} {R : WightmanFamily 2}

/-- The fourth-order witnesses pass from the rounded mesh to the same law
in its prescribed units. -/
theorem fourth_of_selection (hb : UniformBubble ν)
    (ht : IsSubsequentialScalingLimit ν selectionTest a η)
    {c : ℝ} (hc : 0 < c) (heq : μ = η.map (fun ω => c • ω)) :
    HasNegativeFourthCumulants μ ∧ HasNonGaussianMarginal μ := by
  obtain ⟨N, hN, hp, htN⟩ := selection_real_to_inverse ht
  have ht' : IsProbeTangent ν selectionProbe (inverseScale N) η := htN
  obtain ⟨hm, _⟩ := euclidean_of_inverseScale ht'
  obtain ⟨h₄, hg⟩ := negative_of_selection hb hp hN ht' hm
  rw [heq]
  exact ⟨negative_scale h₄ hc, marginal_scale hg hc⟩

/-- Under the square-bubble bound, every reconstruction of the prescribed
limit has a nonzero truncated four-point distribution. -/
theorem FieldLimit.nonGaussian_of_bubble (h : FieldLimit ν a z μ R)
    (hb : UniformBubble ν) : NonGaussianLimit ν a z μ R := by
  obtain ⟨_, η, c, hc, ht, heq⟩ := reduce_units h.mesh h.convergence.1 h.nonzero
  obtain ⟨h₄, hg⟩ := fourth_of_selection hb ht hc heq
  exact h.nonGaussian hg h₄

/-- The only additional lattice input here beyond A₂ is UniformBubble. -/
theorem every_subsequential_limit_is_non_gaussian_qft_of_bubble (ν : CriticalState)
    (hb : UniformBubble ν) (a : ℕ → ℝ) (z : ℝ → NormalizationFactor) (μ : FieldLaw)
    (ha : IsVanishingMesh a) (hw : IsWeakFieldLimit ν atTop a z μ) (hn : IsNonzeroLaw μ) :
    ∃ R : WightmanFamily 2, NonGaussianLimit ν a z μ R := by
  obtain ⟨R,h⟩ := every_subsequential_limit_is_qft ν a z μ ha hw hn
  exact ⟨R, h.nonGaussian_of_bubble hb⟩

theorem every_subsequential_limit_is_non_gaussian_qft_normalized_of_bubble (ν : CriticalState)
    (hb : UniformBubble ν) (p : NormalizationTest) (a : ℕ → ℝ) (μ : FieldLaw)
    (h : IsSubsequentialScalingLimit ν p a μ) :
    ∃ R : WightmanFamily 2, IsNonGaussianQFTLimit ν p a μ R := by
  obtain ⟨R, hr⟩ := every_subsequential_limit_is_qft_normalized ν p a μ h
  obtain ⟨η, c, hc, ht, heq⟩ := normalized_to_selection h
  obtain ⟨h₄, hg⟩ := fourth_of_selection hb ht hc heq
  exact ⟨R, hr, hg, h₄, truncated_of_negative hr.2.2.2.2 h₄⟩

end IsingI
end

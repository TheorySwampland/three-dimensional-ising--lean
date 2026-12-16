module

public import IsingI.Variance
import IsingI.Universal

/-! Comparison of the two quantifier conventions on a *fixed* sequence.
The proofs take each statement as a hypothesis. The only bridge is a
positive change of units, including the comparison of the original moments. -/

@[expose] public section
noncomputable section
namespace IsingI

open Filter MeasureTheory
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTInfra.WightmanAxiom (WightmanFamily)

variable {ν : CriticalState} {a : ℕ → ℝ} {μ : FieldLaw}
  {p : NormalizationTest} {R : WightmanFamily 2}

/-- Express a variance-normalized theory in positive deterministic units. -/
theorem of_variance_qft (h : IsQFTLimit ν p a μ R) :
    ∃ z : ℝ → NormalizationFactor, FieldLimit ν a z μ R := by
  obtain ⟨hn, z, hw⟩ := variance_as_weak_limit (ν := ν) h.1
  exact ⟨z, h.1.1, (reduce_units h.1.1 hw hn).1, hn, fun f => (h.2.2.2.1.1 f).2, h.2.2.2.2⟩

/-- On each fixed sequence, existence in some units is equivalent to
existence in every test's variance units. -/
theorem exists_qft_iff_variance (ν : CriticalState) (a : ℕ → ℝ) :
    (∃ (z : ℝ → NormalizationFactor) (μ : FieldLaw) (R : WightmanFamily 2),
      FieldLimit ν a z μ R) ↔
    (IsVanishingMesh a ∧ ∀ p : NormalizationTest, ∃ (μ : FieldLaw) (R : WightmanFamily 2),
      IsQFTLimit ν p a μ R) := by
  constructor
  · rintro ⟨z, μ, R, h⟩
    refine ⟨h.mesh, fun p => ?_⟩
    obtain ⟨c, T, _, hT, _⟩ := h.variance_units p
    exact ⟨_, T, hT⟩
  · rintro ⟨_, h⟩
    obtain ⟨μ, R, hR⟩ := h selectionTest
    obtain ⟨z, hz⟩ := of_variance_qft hR
    exact ⟨z, μ, R, hz⟩

theorem exists_non_gaussian_qft_iff_variance (ν : CriticalState) (a : ℕ → ℝ) :
    (∃ (z : ℝ → NormalizationFactor) (μ : FieldLaw) (R : WightmanFamily 2),
      NonGaussianLimit ν a z μ R) ↔
    (IsVanishingMesh a ∧ ∀ p : NormalizationTest, ∃ (μ : FieldLaw) (R : WightmanFamily 2),
      IsNonGaussianQFTLimit ν p a μ R) := by
  constructor
  · rintro ⟨z, μ, R, h⟩
    refine ⟨h.mesh, fun p => ?_⟩
    obtain ⟨c, T, _, hT, _⟩ := h.variance_units p
    exact ⟨_, T, hT⟩
  · rintro ⟨_, h⟩
    obtain ⟨μ, R, hR, hm, h₄, ht⟩ := h selectionTest
    obtain ⟨z, hz⟩ := of_variance_qft hR
    exact ⟨z, μ, R, hz, hm, h₄, ht⟩

/-- In the universal direction, it suffices to assume the normalized
assertion at any one prescribed test. The mesh remains fixed. -/
theorem every_limit_qft_iff_variance (ν : CriticalState) (a : ℕ → ℝ) (p : NormalizationTest) :
    (∀ (z : ℝ → NormalizationFactor) (μ : FieldLaw), IsVanishingMesh a →
      IsWeakFieldLimit ν atTop a z μ → IsNonzeroLaw μ →
        ∃ R : WightmanFamily 2, FieldLimit ν a z μ R) ↔
    (∀ μ : FieldLaw, IsSubsequentialScalingLimit ν p a μ →
        ∃ R : WightmanFamily 2, IsQFTLimit ν p a μ R) := by
  constructor
  · intro hall μ ht
    obtain ⟨hn, z, hw⟩ := variance_as_weak_limit (ν := ν) ht
    obtain ⟨R, hR⟩ := hall z μ ht.1 hw hn
    exact ⟨R, variance_qft ht hR.reconstruction⟩
  · intro hall z μ ha hw hn
    obtain ⟨hm, η, c, hc, ht, heq⟩ := reduce_units_for ha hw hn p
    obtain ⟨T, hT⟩ := hall η ht
    obtain ⟨R, hR, _⟩ := reconstruction_scale hT.2.2.2.2 hc
    have h₀ := centered_scale (η := η) (fun f => (hT.2.2.2.1.1 f).2) c
    rw [← heq] at hR h₀
    exact ⟨R, ha, hm, hn, h₀, hR⟩

/-- Changing from normalized units also transfers the same two fourth-order
witnesses. This implication does not use the all-scale bubble inequality. -/
theorem every_limit_non_gaussian_qft_iff_variance (ν : CriticalState)
    (a : ℕ → ℝ) (p : NormalizationTest) :
    (∀ (z : ℝ → NormalizationFactor) (μ : FieldLaw), IsVanishingMesh a →
      IsWeakFieldLimit ν atTop a z μ → IsNonzeroLaw μ →
        ∃ R : WightmanFamily 2, NonGaussianLimit ν a z μ R) ↔
    (∀ μ : FieldLaw, IsSubsequentialScalingLimit ν p a μ →
        ∃ R : WightmanFamily 2, IsNonGaussianQFTLimit ν p a μ R) := by
  constructor
  · intro hall μ ht
    obtain ⟨hn, z, hw⟩ := variance_as_weak_limit (ν := ν) ht
    obtain ⟨R, hR⟩ := hall z μ ht.1 hw hn
    exact ⟨R, variance_qft ht hR.reconstruction, hR.marginal, hR.negative, hR.truncated⟩
  · intro hall z μ ha hw hn
    obtain ⟨hm, η, c, hc, ht, heq⟩ := reduce_units_for ha hw hn p
    obtain ⟨T, hT, hmar, hneg, htr⟩ := hall η ht
    obtain ⟨R, hR, hW⟩ := reconstruction_scale hT.2.2.2.2 hc
    have h₀ := centered_scale (η := η) (fun f => (hT.2.2.2.1.1 f).2) c
    have hmar' := marginal_scale hmar hc
    have hneg' := negative_scale hneg hc
    rw [← heq] at hR h₀ hmar' hneg'
    exact ⟨R, ⟨ha, hm, hn, h₀, hR⟩, hmar', hneg', truncated_scale htr hc hW⟩

end IsingI
end

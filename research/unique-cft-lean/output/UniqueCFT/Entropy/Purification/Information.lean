module

public import UniqueCFT.Entropy.Purification.Bound
public import UniqueCFT.Entropy.Purification.Duality

/-!
# Entropy contribution of a pair of complementary rows

Only rows with nonzero marginal weight enter the pointwise duality
step. The sharp estimates give integrability on both sides separately.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Chart

open Set MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {F : VonNeumannAlgebra H} {n : ℕ} {Ω : H} (e : Chart F n)

theorem row_information_of_duality (hΩ : ‖Ω‖ = 1) (P : VonNeumannAlgebra H) (i : Fin n)
    (he : ∀ t : ℝ, 0 < t → 0 < e.spectrum.weights Ω i →
      t * e.rowResolvent Ω P i t + (e.spectrum.weights Ω i ^ 2 / t) *
        e.rowResolvent Ω (cap P F) i (e.spectrum.weights Ω i ^ 2 / t) =
        e.spectrum.weights Ω i) :
    IntegrableOn (e.rowGap Ω P i) (Ioi 0) ∧
      IntegrableOn (e.rowGap Ω (cap P F) i) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), e.rowGap Ω P i t) +
        (∫ t in Ioi (0 : ℝ), e.rowGap Ω (cap P F) i t) =
        -2 * (e.spectrum.weights Ω i * Real.log (e.spectrum.weights Ω i)) := by
  have hf := e.rowGap_integrable hΩ P i
  have hg := e.rowGap_integrable hΩ (cap P F) i
  refine ⟨hf, hg, row_integral (p := e.spectrum.weights Ω i)
    ((e.ray i).weight_nonneg Ω) hf hg ?_ ?_⟩
  · exact fun hp _ ht => ⟨e.rowGap_zero hΩ _ i hp ht, e.rowGap_zero hΩ _ i hp ht⟩
  · intro t ht hp
    simpa only [rowGap, sub_add_cancel] using he t ht hp

/-- Each pair of complementary rows contributes twice the entropy of
its marginal atom, including a possible zero weight. -/
theorem row_information (hΩ : ‖Ω‖ = 1) (P : VonNeumannAlgebra H) (i : Fin n) :
    IntegrableOn (e.rowGap Ω P i) (Ioi 0) ∧
      IntegrableOn (e.rowGap Ω (cap P F) i) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), e.rowGap Ω P i t) +
        (∫ t in Ioi (0 : ℝ), e.rowGap Ω (cap P F) i t) =
        -2 * (e.spectrum.weights Ω i * Real.log (e.spectrum.weights Ω i)) :=
  e.row_information_of_duality hΩ P i (fun _ ht hp => e.row_duality Ω P i ht hp)

end UniqueCFT.Entropy.PulseWord.Algebra.Chart
end

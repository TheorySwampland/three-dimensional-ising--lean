module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSampleFull

/-! Uniform constants for every occupied subset of a fixed maximum
cardinality. Zero padding also covers the empty support. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Set Metric
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ} {ε : ℝ}

theorem sample (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (N : ℕ) (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), ∀ p : ℕ → E, ∀ s : Finset ℕ, s.card ≤ N →
      (∀ i ∈ s, p i ∈ closedBall 0 r) →
      ∃ V : ℕ → E, (∀ i ∈ s, V i ∈ body F C (p i)) ∧
        (∀ q ∈ gaps s, rate (chord p q) (chord V q) ∈ Icc (1:ℝ) C ∧
          ‖chord V q - rate (chord p q) (chord V q) • chord p q‖ ≤ ε * ‖chord p q‖) ∧
        ∀ a ∈ gaps s, ∀ b ∈ gaps s, 0 < ‖chord p a‖ → ‖chord p a‖ ≤ ‖chord p b‖ →
          rate (chord p b) (chord V b) ≤ rate (chord p a) (chord V a) + ε := by
  obtain ⟨C,hC,r,hr,h⟩ := sample_full hF hz hn N hε
  refine ⟨C,hC,r,hr,?_⟩
  intro p s hs hp
  obtain ⟨V,hV,he,ho⟩ := h p s hs hp
  exact ⟨V,hV,he,fun a ha b hb hd hu => (ho a ha b hb hd hu).1⟩

end UniqueCFT.Rigidity.Velocity.Circuit
end

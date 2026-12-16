module

public import UniqueCFT.Lattice.PlaneRecordWord

/-! Separated mixed readings through the two-copy realization of the
actual Gibbs law. The common spin table, chart and inner products all
come from the chosen finite restrictions of that law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Mutual StripWindow PulseWord.Algebra MeasureTheory
open QFTModel.Ising3D (CriticalState)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q : VonNeumannAlgebra H} {ν : CriticalState}
    {A L B R : ℕ → Finset PlaneSite}

/-- The two classical records are included in the respective endpoint
alphabets before giving an operator its support restriction. -/
def recordPair (hd : ∀ n, Disjoint (A n ∪ L n) (B n ∪ R n)) (n : ℕ) : Pair :=
  ⟨A n ∪ L n, B n ∪ R n, hd n⟩

/-- It suffices to construct the approximation words cofinally along
each subsequence. The interior and exterior charts may differ. -/
theorem MixedComparison.of_recordWords
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hΩ : ‖Ω‖ = 1)
    (ha : ∀ n, Disjoint (A n) (L n)) (hb : ∀ n, Disjoint (B n) (R n))
    (hd : ∀ n, Disjoint (A n ∪ L n) (B n ∪ R n))
    (hi : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ b : ℕ → Finset PlaneSite,
      ∃ (ψ : ℕ → ℕ) (M : Realization (recordPair hd ∘ φ ∘ ψ) ν μ E),
        StrictMono ψ ∧ (∀ n, b (ψ n) ⊆ (M.buffer n).volume) ∧
        M.RecordInterior (fun n => split (ha (φ (ψ n))) rfl)
          (fun n => split (hb (φ (ψ n))) rfl) Ω P Q)
    (ho : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ b : ℕ → Finset PlaneSite,
      ∃ (ψ : ℕ → ℕ) (M : Realization (recordPair hd ∘ φ ∘ ψ) ν μ E),
        StrictMono ψ ∧ (∀ n, b (ψ n) ⊆ (M.buffer n).volume) ∧
        M.RecordExterior (fun n => split (ha (φ (ψ n))) rfl)
          (fun n => split (hb (φ (ψ n))) rfl) Ω P Q) :
    MixedComparison ν A L B R (mutualInfo Ω P Q) := by
  apply MixedComparison.of_cofinal_recordTrials hΩ ha hb hd
  · intro φ hφ b
    obtain ⟨ψ, M, hψ, hu, hm⟩ := hi φ hφ b
    exact ⟨ψ, fun n => (M.buffer n).volume, hψ, hu, M.record_interior_trials hm⟩
  · intro φ hφ b
    obtain ⟨ψ, M, hψ, hu, hm⟩ := ho φ hφ b
    exact ⟨ψ, fun n => (M.buffer n).volume, hψ, hu, M.record_exterior_trials hm⟩

end UniqueCFT
end

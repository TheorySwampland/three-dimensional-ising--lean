module

public import UniqueCFT.Lattice.PlaneRecordAlignment
public import UniqueCFT.Entropy.MatrixComparison

/-!
# Cofinal trial recovery on finite restrictions of the actual spin field

Each comparison may pass to its own further subsequence. The finite
restriction is free to grow beyond any requested lower threshold, so
the recovery need not approximate a prescribed rate of growth.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Mutual Entropy.Kosaki Filter StripWindow PulseWord.Algebra
open QFTModel.Ising3D (CriticalState)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q : VonNeumannAlgebra H} {ν : CriticalState}
    {A L B R : ℕ → Finset PlaneSite}

theorem MixedComparison.of_cofinal_recordTrials (hΩ : ‖Ω‖ = 1)
    (ha : ∀ n, Disjoint (A n) (L n)) (hb : ∀ n, Disjoint (B n) (R n))
    (hd : ∀ n, Disjoint (A n ∪ L n) (B n ∪ R n))
    (hi : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ b : ℕ → Finset PlaneSite,
      ∃ (ψ : ℕ → ℕ) (U : ℕ → Finset PlaneSite), StrictMono ψ ∧ (∀ n, b (ψ n) ⊆ U n) ∧
        BoundedRecordTrials (fun n => split (ha (φ (ψ n))) rfl)
          (fun n => split (hb (φ (ψ n))) rfl)
          (fun n => finiteJoint (planeLaw ν) (U n) (hd (φ (ψ n)))) Ω P Q)
    (ho : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ b : ℕ → Finset PlaneSite,
      ∃ (ψ : ℕ → ℕ) (U : ℕ → Finset PlaneSite), StrictMono ψ ∧ (∀ n, b (ψ n) ⊆ U n) ∧
        RecordOuterTrials (fun n => split (ha (φ (ψ n))) rfl)
          (fun n => split (hb (φ (ψ n))) rfl)
          (fun n => finiteJoint (planeLaw ν) (U n) (hd (φ (ψ n)))) Ω P Q) :
    MixedComparison ν A L B R (mutualInfo Ω P Q) := by
  let W := fun n => (⟨A n ∪ L n, B n ∪ R n, hd n⟩ : StripWindow.Pair)
  refine ⟨ha, hb, hd, resolvent Ω P Q, rfl,
    (integrand_continuous hΩ P Q).aestronglyMeasurable measurableSet_Ioi,
    fun _ ht => resolvent_lower hΩ P Q ht,
    InnerComparison.of_subsequence ?_, OuterComparison.of_subsequence ?_⟩
  · intro φ hφ
    obtain ⟨b, h⟩ := align_plane_restrictions ν (W ∘ φ)
    obtain ⟨ψ, U, hψ, hU, ht⟩ := hi φ hφ b
    have hh := (h ψ hψ U hU).readPair
      (fun n => split (ha (φ (ψ n))) rfl) (fun n => split (hb (φ (ψ n))) rfl)
    refine ⟨ψ, hψ, ?_⟩
    exact (hh.inner ht.measured).comparison (fun n =>
      mixedJoint_posSemidef _ (ha (φ (ψ n))) (hb (φ (ψ n))) (hd (φ (ψ n))))
  · intro φ hφ
    obtain ⟨b, h⟩ := align_plane_restrictions ν (W ∘ φ)
    obtain ⟨ψ, U, hψ, hU, ht⟩ := ho φ hφ b
    have hh := (h ψ hψ U hU).readPair
      (fun n => split (ha (φ (ψ n))) rfl) (fun n => split (hb (φ (ψ n))) rfl)
    refine ⟨ψ, hψ, ?_⟩
    exact (hh.outer (ht.trials (fun n => finiteJoint_posSemidef
      (planeLaw ν) (U n) (hd (φ (ψ n)))))).comparison hΩ

end UniqueCFT
end

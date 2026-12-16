module

public import UniqueCFT.Entropy.WordAlgebra

/-! Recover an update projection from simultaneous tests by smaller
updates. No choice of direct-integral coordinates is involved. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : VonNeumannAlgebra H} {P : H →L[ℂ] H}

theorem projection_mem_of_fixed (hp : IsStarProjection P)
    (h : ∀ a ∈ T.commutant, ∀ x, P x = x → P (a x) = a x) : P ∈ T := by
  apply (VonNeumannAlgebra.IsStarProjection.mem_iff hp T).mpr
  intro a ha
  rw [Module.End.mem_invtSubmodule]
  rintro _ ⟨x, rfl⟩
  have hx : P (P x) = P x :=
    congrArg (fun u : H →L[ℂ] H => u x) hp.isIdempotentElem
  exact ⟨a (P x), h a ha _ hx⟩

/-- A property of vectors is tested by first applying a local multiplier
and then checking that a local update fixes the resulting vector. -/
def FixedTest (T : VonNeumannAlgebra H) (E : H → Prop) : Prop :=
  ∃ Q ∈ T, ∃ D ∈ T, ∀ x : H, E x ↔ Q (D x) = D x

theorem FixedTest.invariant {E : H → Prop} (h : FixedTest T E) {a : H →L[ℂ] H}
    (ha : a ∈ T.commutant) {x : H} (hx : E x) : E (a x) := by
  obtain ⟨Q, hQ, D, hD, he⟩ := h
  have hc (B : H →L[ℂ] H) (hB : B ∈ T) (y : H) : B (a y) = a (B y) :=
    congrArg (fun u : H →L[ℂ] H => u y) (mem_commutant_iff.mp ha _ hB)
  rw [he, hc D hD, hc Q hQ, (he x).mp hx]

/-- The tested properties can be indexed by all small open pieces of
a cover. There is no countability or nesting restriction. -/
theorem projection_mem_of_tests {ι : Sort*} {E : ι → H → Prop} (hp : IsStarProjection P)
    (he : ∀ x, P x = x ↔ ∀ i, E i x) (ht : ∀ i, FixedTest T (E i)) : P ∈ T := by
  apply projection_mem_of_fixed hp
  intro a ha x hx
  exact (he _).mpr fun i => (ht i).invariant ha ((he _).mp hx i)

end UniqueCFT.Entropy.Planar
end

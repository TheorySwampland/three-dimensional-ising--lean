module

public import UniqueCFT.Entropy.Pulse.Tests
public import UniqueCFT.Entropy.WordIntrinsic
public import UniqueCFT.Entropy.Planar.Matrix

/-! Compactly supported matrix tests from an inner family of finite
spacelike unions. The interior of a Cauchy slice can be approximated
this way without any approximation assumption on arbitrary spacetime
opens. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge PulseWord.Algebra Set TopologicalSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {V : Set Point}

/-- The empty measurement has a single scalar factor. -/
theorem empty_approximable [Nontrivial H] (N : Net H) : Approximable (N.alg ∅) := by
  let F := fun _ : Set ℂ => (∅ : Planar.Operators H)
  have he : N.alg ∅ = Planar.algebra F ∅ := by
    refine le_antisymm (N.generate _ _ isOpen_empty fun _ h => h.elim) ?_
    exact Planar.algebra_le.mpr fun _ h => h.elim
  rw [he]
  exact Planar.approximable_of_scalar fun _ h => h.elim

variable [SeparableSpace H]

/-- A compact exhaustion may use any inner algebra extending the
original open-set reading, with a support still inside the target. -/
theorem compactTests_of_inner (ho : IsOpen V)
    (hi : ∀ U, IsOpen U → IsCompact (closure U) → closure U ⊆ V →
      ∃ (B : VonNeumannAlgebra H) (K : Set Point), Approximable B ∧ IsCompact K ∧
        K ⊆ V ∧ N.alg U ≤ B ∧ B ≤ N.alg K) : Nonempty (CompactTests N V) := by
  obtain ⟨U, hU, hK, hs, he⟩ := exists_exhaustion N ho
  choose B K hB hk hv hu hb using fun n => hi (U n) (hU n) (hK n) (hs n)
  have ha : N.alg V ≤ limitHull B := by
    intro x hx
    obtain ⟨f, C, hf, hC, ht⟩ := limitHull.approx he x hx
    have h : Approx B x := ⟨f, C, fun n => hu n (hf n), hC, ht⟩
    exact mem_limitHull.mpr (Set.subset_centralizer_centralizer h)
  obtain ⟨A, hA, hm⟩ := exists_matrices_of_limitHull hB
    (fun n => (hb n).trans (N.mono (hv n))) ha
  exact ⟨⟨A, hm, fun n => ⟨K n, hk n, hv n, (hA n).trans (hb n)⟩⟩⟩

variable [Nontrivial H]

theorem approximable_union {ι : Type*} (hl : Local N.alg) (U : ι → Set Point)
    (ho : ∀ i, IsOpen (U i)) (ha : ∀ i, Approximable (N.alg (U i)))
    (hs : ∀ i j, i ≠ j → ∀ x ∈ U i, ∀ y ∈ U j, spacelike x y)
    (I : Finset ι) : Approximable (N.alg (⋃ i ∈ I, U i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using empty_approximable N
  | @insert i I hi ih =>
    have hopen : IsOpen (⋃ j ∈ I, U j) := isOpen_biUnion fun j _ => ho j
    have he : N.alg (U i ∪ ⋃ j ∈ I, U j) = join (N.alg (U i)) (N.alg (⋃ j ∈ I, U j)) := by
      refine le_antisymm (N.generate _ _ ((ho i).union hopen) ?_)
        (join_le.mpr ⟨N.mono subset_union_left, N.mono subset_union_right⟩)
      rintro p (hp | hp)
      · exact ⟨_, ho i, hp, le_join_left _ _⟩
      · exact ⟨_, hopen, hp, le_join_right _ _⟩
    rw [Finset.set_biUnion_insert, he]
    refine (ha i).join_of_apart ih (hl _ _ hopen (ho i) ?_)
    intro y hy x hx
    obtain ⟨j, hj, hy⟩ := mem_iUnion₂.mp hy
    exact hs j i (fun he => hi (he ▸ hj)) _ hy _ hx

/-- Only finitely many spacelike faces are needed at each stage.
The inclusion of algebras is weaker than containment of spacetime
regions and is the place where propagation from a time slice enters. -/
theorem compactTests_of_pieces (hl : Local N.alg) (ho : IsOpen V)
    (hi : ∀ U, IsOpen U → IsCompact (closure U) → closure U ⊆ V →
      ∃ (n : ℕ) (W : Fin n → Set Point), (∀ i, IsOpen (W i)) ∧
        (∀ i, Approximable (N.alg (W i))) ∧
        (∀ i, IsCompact (closure (W i))) ∧ (∀ i, closure (W i) ⊆ V) ∧
        (∀ i j, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j, spacelike x y) ∧
        N.alg U ≤ N.alg (⋃ i, W i)) : Nonempty (CompactTests N V) := by
  apply compactTests_of_inner ho
  intro U hU hK hV
  obtain ⟨n, W, hW, ha, hk, hv, hs, hu⟩ := hi U hU hK hV
  refine ⟨N.alg (⋃ i, W i), ⋃ i, closure (W i), ?_, isCompact_iUnion hk,
    iUnion_subset hv, hu, N.mono (iUnion_mono fun _ => subset_closure)⟩
  simpa only [Finset.mem_univ, iUnion_true] using
    approximable_union hl W hW ha hs Finset.univ

end UniqueCFT.Entropy.Pulse
end

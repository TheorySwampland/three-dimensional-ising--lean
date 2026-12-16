module

public import UniqueCFT.Lattice.ExternalField.Conditioning

/-!
# Replacing one patch at a time

A change of the signs on a large block factors through single-patch
changes. At each step the complementary spins are pinned. Patches may
overlap, and their cross-ratio bounds may be different.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open scoped Classical

variable {V : Type*} [Fintype V] {ι : Type*}

private def subPattern {S P : Finset V} (h : P ⊆ S) (u : ↥S → Bool) :
    ↥P → Bool := fun x => u ⟨x.val, h x.property⟩

private theorem weight_split (J : V → V → ℝ) (g : V → ℝ) (S T P : Finset V)
    (hp : P ⊆ S) (u : ↥S → Bool) (v : ↥T → Bool) :
    blockWeight J g S T u v =
      pinnedBlockWeight J g P T (S \ P) (subPattern Finset.sdiff_subset u)
        (subPattern hp u) v := by
  apply Finset.sum_congr rfl
  intro σ _
  have he : (fun x : ↥S => σ x.val) = u ↔
      (fun x : ↥P => σ x.val) = subPattern hp u ∧
      (fun x : ↥(S \ P) => σ x.val) = subPattern Finset.sdiff_subset u := by
    constructor
    · intro h
      constructor
      · exact funext fun x => congrFun h ⟨x.val, hp x.property⟩
      · exact funext fun x => congrFun h ⟨x.val, Finset.sdiff_subset x.property⟩
    · rintro ⟨h₁, h₂⟩
      funext x
      by_cases hx : x.val ∈ P
      · exact congrFun h₁ ⟨x.val, hx⟩
      · exact congrFun h₂ ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, hx⟩⟩
  simp only [he, and_comm, and_left_comm]

private theorem odds_iff {a b c d C : ℝ} (hb : 0 < b) (hd : 0 < d) :
    a / b ≤ C * (c / d) ↔ a * d ≤ C * (b * c) := by
  rw [← mul_div_assoc, div_le_div_iff₀ hb hd, mul_assoc, mul_comm c b]

/-- Changing signs on one patch costs at most its uniform cross-ratio bound,
even when every sign on the remainder of the block is held fixed. -/
theorem patch_odds_le (J : V → V → ℝ) (g : V → ℝ) (S T P : Finset V)
    (hST : Disjoint S T) (hp : P ⊆ S) {C : ℝ}
    (h : ∀ f, CrossRatioBound (blockWeight J f P T) C)
    (u u' : ↥S → Bool) (v v' : ↥T → Bool)
    (hu : ∀ x : ↥S, x.val ∉ P → u x = u' x) :
    blockWeight J g S T u v / blockWeight J g S T u v' ≤
      C * (blockWeight J g S T u' v / blockWeight J g S T u' v') := by
  rw [odds_iff (blockWeight_pos J g S T hST _ _) (blockWeight_pos J g S T hST _ _)]
  have he : subPattern (Finset.sdiff_subset (t := P)) u =
      subPattern Finset.sdiff_subset u' :=
    funext fun x => hu _ (Finset.mem_sdiff.mp x.property).2
  simp only [weight_split J g S T P hp, he]
  exact crossRatioBound_pinnedBlockWeight J g P T (S \ P) _ h _ _ _ _

/-- A finite patch cover turns bounds uniform in the background field
into a bound on the whole block. A site in several patches is changed at
its first occurrence and never changed back. -/
theorem crossRatioBound_of_cover (J : V → V → ℝ) (g : V → ℝ) (S T : Finset V)
    (hST : Disjoint S T) (I : Finset ι) (P : ι → Finset V) (C : ι → ℝ)
    (hp : ∀ i ∈ I, P i ⊆ S) (hcov : ∀ x ∈ S, ∃ i ∈ I, x ∈ P i)
    (hC : ∀ i ∈ I, 0 ≤ C i) (h : ∀ i ∈ I, ∀ f, CrossRatioBound (blockWeight J f (P i) T) (C i)) :
    CrossRatioBound (blockWeight J g S T) (∏ i ∈ I, C i) := by
  intro u u' v v'
  rw [← odds_iff (blockWeight_pos J g S T hST _ _) (blockWeight_pos J g S T hST _ _)]
  let L := fun a => blockWeight J g S T a v / blockWeight J g S T a v'
  suffices haux : ∀ K : Finset ι, K ⊆ I → ∀ a : ↥S → Bool,
      (∀ x : ↥S, a x ≠ u' x → ∃ i ∈ K, x.val ∈ P i) →
      L a ≤ (∏ i ∈ K, C i) * L u' from
    haux I (Finset.Subset.refl _) u fun x _ => hcov x.val x.property
  intro K
  induction K using Finset.induction_on with
  | empty =>
    intro _ a ha
    have he : a = u' := by
      funext x
      by_contra hx
      obtain ⟨i, hi, _⟩ := ha x hx
      exact Finset.notMem_empty i hi
    simp [he]
  | @insert i K hi ih =>
    intro hK a ha
    have hiI := hK (Finset.mem_insert_self i K)
    let m : ↥S → Bool := fun x => if x.val ∈ P i then u' x else a x
    have hstep : L a ≤ C i * L m :=
      patch_odds_le J g S T (P i) hST (hp i hiI) (h i hiI) a m v v'
        fun x hx => (ite_eq_right hx).symm
    have hrest : L m ≤ (∏ j ∈ K, C j) * L u' := by
      apply ih (Finset.Subset.trans (Finset.subset_insert i K) hK)
      intro x hx
      have hxi : x.val ∉ P i := fun he => hx (ite_eq_left he)
      obtain ⟨j, hj, hjx⟩ := ha x (fun he => hx ((ite_eq_right hxi).trans he))
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (hxi hjx).elim
      · exact ⟨j, hj, hjx⟩
    rw [Finset.prod_insert hi, mul_assoc]
    exact hstep.trans (mul_le_mul_of_nonneg_left hrest (hC i hiI))

end UniqueCFT.Mixing
end

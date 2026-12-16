module

public import UniqueCFT.Lattice.Fusion.GhostBound

/-!
# Deleting ordinary vertices in a two-probe comparison

The bound is expressed wholly inside the augmented graph. An arbitrary
deletion removes the same ordinary vertices on each side, and neither
ghost is needed on the right.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open ConstructiveQFT.Model.Ising3D.ScalingLimit RandomCurrent

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (g : Graph V E) (h k : V → ℝ) (hh : 0 ≤ h) (hk : 0 ≤ k)

private theorem sum_to_support (D S T : Finset V)
    (hs : ∀ i ∉ S, h i = 0) (ht : ∀ i ∉ T, k i = 0) :
    (∑ i ∈ D, ∑ j ∈ D, h i * k j * g.corr D i j) =
      ∑ p ∈ S ×ˢ T, h p.1 * k p.2 * g.corrIn D p.1 p.2 := by
  let f (p : V × V) := h p.1 * k p.2 * g.corrIn D p.1 p.2
  calc
    _ = ∑ p ∈ D ×ˢ D, f p := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      simp [f, Graph.corrIn, hi, hj]
    _ = ∑ p, f p := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro p _ hp
      simp only [Finset.mem_product] at hp
      simp [f, Graph.corrIn, hp]
    _ = _ := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro p _ hp
      by_cases hi : p.1 ∈ S
      · have hj : p.2 ∉ T := fun hj => hp (Finset.mem_product.mpr ⟨hi,hj⟩)
        simp [ht _ hj]
      · simp [hs _ hi]

theorem ghost_after_deletion (S T : Finset V)
    (hs : ∀ i ∉ S, h i = 0) (ht : ∀ i ∉ T, k i = 0) :
    ∀ U ⊆ ordinary (Finset.univ : Finset V),
      (ghost g h k hh hk).corrIn (Finset.univ \ U) (.inr false) (.inr true) ≤
      ∑ i ∈ S ×ˢ T, (h i.1 * k i.2) *
        (ghost g h k hh hk).corrIn (ordinary Finset.univ \ U) (.inl i.1) (.inl i.2) := by
  intro U hu
  let D := (Finset.univ : Finset V).filter fun i => Sum.inl i ∉ U
  have hnone (b : Bool) : Sum.inr b ∉ U := by
    intro hb
    have hh := hu hb
    simp [ordinary] at hh
  have he : (Finset.univ : Finset (V ⊕ Bool)) \ U = lifted D := by
    ext (i|b) <;> simp [D, hnone]
  have hb : ordinary (Finset.univ : Finset V) \ U = ordinary D := by
    ext (i|b) <;> simp [D, ordinary]
  rw [he, hb, Graph.corrIn, ite_eq_left ⟨inr_mem_lifted _ _, inr_mem_lifted _ _⟩]
  simp only [ghost_corrIn_ordinary]
  exact (ghost_bound g h k hh hk D).trans_eq (sum_to_support g h k D S T hs ht)

end UniqueCFT.Fusion
end

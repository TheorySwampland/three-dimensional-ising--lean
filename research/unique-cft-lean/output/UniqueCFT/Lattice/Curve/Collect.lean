module

public import UniqueCFT.Lattice.Curve.Merge
public import UniqueCFT.Entropy.Curve.Gate
public import UniqueCFT.Entropy.Pulse.Charge

/-! Restoring all local contacts in the order in which they were cut.
The correction at a new cut compares it to the whole preceding group.
Empty families need no limiting pair information. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open PulseWord.Algebra Set Filter
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {S : Finset Site → ℝ} {N : ℕ → ℝ}
    {B U V : ℕ → Set ℂ} {n : ℕ}

structure CrossTerms (S : Finset Site → ℝ) (N : ℕ → ℝ) (Ω : H)
    (M : Set ℂ → VonNeumannAlgebra H) (B U V A X Y : Set ℂ) : Prop where
  base : Converges (fun n => pairMean S (N n) B A)
    (ENNReal.ofReal (mutualInfo Ω (M B) (M A)))
  left : Converges (fun n => pairMean S (N n) (B ∪ U) (A ∪ X))
    (ENNReal.ofReal (mutualInfo Ω (M (B ∪ U)) (M (A ∪ X))))
  right : Converges (fun n => pairMean S (N n) (B ∪ V) (A ∪ Y))
    (ENNReal.ofReal (mutualInfo Ω (M (B ∪ V)) (M (A ∪ Y))))
  full : Converges (fun n => pairMean S (N n) (B ∪ U ∪ V) (A ∪ X ∪ Y))
    (ENNReal.ofReal (mutualInfo Ω (M (B ∪ U ∪ V)) (M (A ∪ X ∪ Y))))

theorem Transfers.empty : Transfers S N Ω M ∅ ∅ ∅ := by
  have hj : join (M ∅) (M ∅) = M ∅ :=
    le_antisymm (join_le.mpr ⟨le_rfl,le_rfl⟩) (le_join_left _ _)
  have hs (s : ℝ) : reading S s ∅ ∅ ∅ = 0 := by
    simp only [reading,Geometry.conditional,union_self]
    ring
  simp only [Transfers,charge,hj,chargeAt_self,hs,ENNReal.toReal_zero]
  exact ⟨ENNReal.zero_ne_top,tendsto_const_nhds⟩

private theorem collect_start (A : ℕ → Set ℂ) : collect A 0 = ∅ := by simp [collect]

private theorem collect_next (A : ℕ → Set ℂ) (k : ℕ) :
    collect A (k+1) = A k ∪ collect A k := by
  ext z
  simp only [collect,mem_iUnion,mem_union]
  constructor
  · rintro ⟨i,hi,hz⟩
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with hi | hi
    · exact Or.inl (hi ▸ hz)
    exact Or.inr ⟨i,hi,hz⟩
  rintro (hz | ⟨i,hi,hz⟩)
  · exact ⟨k,Nat.lt_succ_self _,hz⟩
  exact ⟨i,Nat.lt_succ_of_lt hi,hz⟩

theorem Windows.collect (hw : ∀ k < n, Windows (B k) (U k) (V k))
    (hd : ∀ k < n, Disjoint (closure (B k ∪ U k ∪ V k))
      (closure (collect B k ∪ collect U k ∪ collect V k))) :
    Windows (collect B n) (collect U n) (collect V n) := by
  induction n with
  | zero =>
    simp only [collect_start]
    exact ⟨isOpen_empty,isOpen_empty,isOpen_empty,Bornology.isBounded_empty,
      Bornology.isBounded_empty,Bornology.isBounded_empty,by simp,by simp,by simp⟩
  | succ n ih =>
    simp only [collect_next]
    exact (hw n (Nat.lt_succ_self _)).merge
      (ih (fun k hk => hw k (Nat.lt_succ_of_lt hk)) (fun k hk => hd k (Nat.lt_succ_of_lt hk)))
      ((hd n (Nat.lt_succ_self _)).mono subset_closure subset_closure)

variable [TopologicalSpace.SeparableSpace H]

theorem Transfers.collect (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M) (hc : CircleCover M 1)
    (hp : PairTransfer S N Ω M) (hw : ∀ k < n, Windows (B k) (U k) (V k))
    (ht : ∀ k < n, Transfers S N Ω M (B k) (U k) (V k))
    (hd : ∀ k < n, Disjoint (closure (B k ∪ U k ∪ V k))
      (closure (collect B k ∪ collect U k ∪ collect V k)))
    (he : ∀ k < n, 0 < k → CrossTerms S N Ω M (B k) (U k) (V k)
      (collect B k) (collect U k) (collect V k)) :
    Transfers S N Ω M (collect B n) (collect U n) (collect V n) := by
  induction n with
  | zero => simpa only [collect_start] using (Transfers.empty (S := S) (N := N) (Ω := Ω) (M := M))
  | succ n ih =>
    simp only [collect_next]
    rcases Nat.eq_zero_or_pos n with h | hn
    · subst n
      simpa only [collect_start,union_empty] using ht 0 (Nat.lt_succ_self 0)
    have hw' := fun k hk => hw k (Nat.lt_succ_of_lt (show k < n from hk))
    have hd' := fun k hk => hd k (Nat.lt_succ_of_lt (show k < n from hk))
    have h₁ := hw n (Nat.lt_succ_self _)
    have h₂ := Windows.collect hw' hd'
    have hsep := hd n (Nat.lt_succ_self _)
    have hf := hp.finite ((h₁.base.union h₁.left).union h₁.right)
      ((h₁.base_bound.union h₁.left_bound).union h₁.right_bound)
      ((h₂.base.union h₂.left).union h₂.right)
      ((h₂.base_bound.union h₂.left_bound).union h₂.right_bound) hsep
    have hcross := he n (Nat.lt_succ_self _) hn
    exact (ht n (Nat.lt_succ_self _)).merge (ih hw' (fun k hk => ht k (Nat.lt_succ_of_lt hk))
      hd' (fun k hk => he k (Nat.lt_succ_of_lt hk))) hΩ hm hc h₁ h₂
      (hsep.mono subset_closure subset_closure) hf hcross.base hcross.left hcross.right hcross.full

end UniqueCFT.Entropy.Sweep.Curve
end

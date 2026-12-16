module

public import UniqueCFT.Analysis.Rigidity.Velocity.RefineJoint

/-! To refine a configuration of n velocities at once we impose one
compact convex constraint for each choice of an index and a neighbor.
Helly's theorem in the product space reduces this to n*d+1 additional
points. Iteration only enlarges the initial configuration size. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} {C : ℝ} {K : E → Set E} {n : ℕ}

def order (d : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | k+1, n => order d k (n + (n*d+1))

theorem Together.step (h : Together S C K (n + (n*finrank ℝ E+1))) (hs : S.Nonempty)
    (hc : ∀ x, Convex ℝ (K x)) (hk : ∀ x, IsCompact (K x)) :
    Together S C (refine S C 1 K) n := by
  intro p hp
  have he : (⋂ t : Fin n × S, joined S C K p t).Nonempty := by
    apply Convex.helly_theorem_compact' (𝕜 := ℝ) (joined_convex hc p) (joined_compact hk p)
    intro I hI
    have hi : I.card ≤ n*finrank ℝ E+1 := by
      simpa [Module.finrank_pi_fintype] using hI
    let q : Fin n ⊕ ↥I → E := Sum.elim p (fun i => i.val.2.val)
    have hq (i) : q i ∈ S := by
      cases i with
      | inl i => exact hp i
      | inr i => exact i.val.2.property
    have hN : Fintype.card (Fin n ⊕ ↥I) ≤ n + (n*finrank ℝ E+1) := by
      simpa using Nat.add_le_add_left hi n
    obtain ⟨V,hV⟩ := h.restrict hs hN hq
    refine ⟨fun i => V (.inl i),mem_iInter₂.mpr fun t ht => ?_⟩
    exact ⟨⟨fun i => hV.1 (.inl i),fun i j => hV.2 (.inl i) (.inl j)⟩,
      hV.1 (.inl t.1),V (.inr ⟨t,ht⟩),hV.1 (.inr ⟨t,ht⟩),hV.2 (.inl t.1) (.inr ⟨t,ht⟩)⟩
  obtain ⟨V,hV⟩ := he
  refine ⟨V,fun i => ?_,fun i j => (mem_iInter.mp hV (i,⟨_,hp i⟩)).1.2 i j⟩
  exact ⟨(mem_iInter.mp hV (i,⟨_,hp i⟩)).1.1 i,
    fun y hy => (mem_iInter.mp hV (i,⟨y,hy⟩)).2.2⟩

theorem Together.refined (k : ℕ)
    (h : Together S C K (order (finrank ℝ E) k n)) (hs : S.Nonempty)
    (hc : ∀ x, Convex ℝ (K x)) (hk : ∀ x, IsCompact (K x)) :
    Together S C (refine S C k K) n := by
  induction k generalizing n with
  | zero => exact h
  | succ k ih =>
    rw [order] at h
    exact (ih h).step hs (refine_convex hc k) (refine_compact hk k)

end UniqueCFT.Rigidity.Velocity
end

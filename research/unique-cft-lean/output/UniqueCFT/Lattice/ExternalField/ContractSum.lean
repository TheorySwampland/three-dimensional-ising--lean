module

public import UniqueCFT.Lattice.ExternalField.Contract

/-!
# Counting the free copies left behind by contraction

At a specified terminal sign, the contraction map onto the original
pinned configurations has constant fiber cardinality. An involution
exchanging the redundant spins with an independent pattern computes
this factor without assuming the block is nonempty.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

variable {V : Type} [DecidableEq V] (S : Finset V)

private def overwrite (σ : V → Bool) (u : ↥S → Bool) (i : V) : Bool :=
  if hi : i ∈ S then u ⟨i, hi⟩ else σ i

private theorem restrict_overwrite (σ : V → Bool) (u : ↥S → Bool) :
    (fun i : ↥S => overwrite S σ u i.val) = u := by
  funext i
  simp [overwrite, i.property]

private def swapPattern : Equiv.Perm ((V → Bool) × (↥S → Bool)) where
  toFun p := (overwrite S p.1 p.2, fun i => p.1 i.val)
  invFun p := (overwrite S p.1 p.2, fun i => p.1 i.val)
  left_inv p := by
    refine Prod.ext ?_ (restrict_overwrite S p.1 p.2)
    funext i
    by_cases hi : i ∈ S <;> simp [overwrite, hi]
  right_inv p := by
    refine Prod.ext ?_ (restrict_overwrite S p.1 p.2)
    funext i
    by_cases hi : i ∈ S <;> simp [overwrite, hi]

private def unpair (b : Bool) (σ : V → Bool) : Option V → Bool
  | none => b
  | some i => σ i

private def unpairEquiv : (Bool × (V → Bool)) ≃ (Option V → Bool) where
  toFun p := unpair p.1 p.2
  invFun τ := (τ none, fun i => τ (some i))
  left_inv _ := rfl
  right_inv τ := by funext i; cases i <;> rfl

private theorem unpair_contract (b : Bool) (σ : V → Bool) :
    unpair b σ ∘ contractVertex S = overwrite S σ (fun _ => b) := by
  funext i
  by_cases hi : i ∈ S <;> simp [contractVertex, overwrite, unpair, hi]

variable [Fintype V]

private theorem overwrite_sum (u : ↥S → Bool) (F : (V → Bool) → ℝ) :
    (∑ σ, F (overwrite S σ u)) =
      (Fintype.card (↥S → Bool) : ℝ) *
      ∑ σ : V → Bool, if (fun i : ↥S => σ i.val) = u then F σ else 0 := by
  have hs (σ : V → Bool) (v : ↥S → Bool) :
      swapPattern S (σ, v) = (overwrite S σ v, fun i => σ i.val) := rfl
  have he := Equiv.sum_comp (swapPattern S)
    (fun p => if (fun i : ↥S => p.1 i.val) = u then F p.1 else 0)
  simpa only [Fintype.sum_prod_type, hs, restrict_overwrite,
    Fintype.sum_ite_eq', Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] using he

/-- Counting identity valid for every real-valued test on original spins. -/
theorem contract_sum (b : Bool) (F : (V → Bool) → ℝ) :
    (∑ τ : Option V → Bool, if τ none = b then F (τ ∘ contractVertex S) else 0) =
      (Fintype.card (↥S → Bool) : ℝ) *
      ∑ σ : V → Bool, if (fun i : ↥S => σ i.val) = (fun _ => b) then F σ else 0 := by
  have hs (a : Bool) (σ : V → Bool) : unpairEquiv (a, σ) = unpair a σ := rfl
  rw [← overwrite_sum, ← unpairEquiv.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b]
  · simp only [hs, unpair_contract, unpair, ↓reduceIte]
  · intro a _ ha
    simp [hs, unpair, ha]
  · simp

end UniqueCFT.Mixing
end

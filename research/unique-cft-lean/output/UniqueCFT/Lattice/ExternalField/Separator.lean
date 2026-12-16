module

public import UniqueCFT.Lattice.ExternalField.Conditioning
public import UniqueCFT.Lattice.ExternalField.PinnedAverage
public import UniqueCFT.Lattice.Record.Exchange
import Mathlib.Tactic.FieldSimp

/-!
# Exact finite Gibbs factorization across a separator

Exchange the far side in two configurations that agree on the separator.
This proves a conditional independence identity for the unnormalized
weights. Summing over the separating spins gives a product of two tables.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open Record

variable {V : Type*}

/-- A cut with the near block on its complement, the far block on its
inside, and every crossing interaction incident to the separator. -/
def Separates (J : V → V → ℝ) (S U T : Finset V) : Prop :=
  ∃ X : Set V, (∀ i ∈ S, i ∉ X) ∧ (∀ i ∈ T, i ∈ X) ∧
    ∀ i ∈ X, ∀ j ∉ X, i ∈ U ∨ j ∈ U ∨ (J i j = 0 ∧ J j i = 0)

theorem patternEvent_agree {U : Finset V} {w : ↥U → Bool}
    {σ τ : V → Bool} (hσ : σ ∈ patternEvent U w) (hτ : τ ∈ patternEvent U w)
    {i : V} (hi : i ∈ U) : σ i = τ i := by
  change (fun x : ↥U => σ x.val) = w at hσ
  change (fun x : ↥U => τ x.val) = w at hτ
  exact congrFun (hσ.trans hτ.symm) ⟨i, hi⟩

private theorem splice_pattern {U : Finset V} {w : ↥U → Bool} (X : Set V)
    {σ τ : V → Bool} (hσ : σ ∈ patternEvent U w) (hτ : τ ∈ patternEvent U w) :
    splice X σ τ ∈ patternEvent U w :=
  (patternEvent_local U w σ _ (fun _ hi => (splice_agree (patternEvent_agree hσ hτ hi)).symm)).mp hσ

private theorem splice_keep {S : Finset V} {u : ↥S → Bool} {X : Set V}
    (hS : ∀ i ∈ S, i ∉ X) {σ τ : V → Bool} (hσ : σ ∈ patternEvent S u) :
    splice X σ τ ∈ patternEvent S u :=
  (patternEvent_local S u σ _ (fun _ hi => (splice_out (hS _ hi) σ τ).symm)).mp hσ

private theorem splice_take {T : Finset V} {v : ↥T → Bool} {X : Set V}
    (hT : ∀ i ∈ T, i ∈ X) {σ τ : V → Bool} (hτ : τ ∈ patternEvent T v) :
    splice X σ τ ∈ patternEvent T v :=
  (patternEvent_local T v τ _ (fun _ hi => (splice_in (hT _ hi) σ τ).symm)).mp hτ

variable [Fintype V] (J : V → V → ℝ) (g : V → ℝ) (S U T : Finset V)

theorem blockWeight_eq_weightSum (u : ↥S → Bool) (v : ↥T → Bool) :
    blockWeight J g S T u v = weightSum (mass J g) (patternEvent S u ∩ patternEvent T v) := by
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : (fun x : ↥S => σ x.val) = u ∧ (fun y : ↥T => σ y.val) = v <;>
    simp [patternEvent, h]

theorem pinnedBlockWeight_eq_weightSum (w : ↥U → Bool) (u : ↥S → Bool) (v : ↥T → Bool) :
    pinnedBlockWeight J g S T U w u v =
      weightSum (mass J g) (patternEvent S u ∩ (patternEvent T v ∩ patternEvent U w)) := by
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : (fun x : ↥S => σ x.val) = u ∧ (fun y : ↥T => σ y.val) = v ∧
      (fun z : ↥U => σ z.val) = w <;> simp [patternEvent, h]

theorem sum_pinnedBlockWeight (u : ↥S → Bool) (v : ↥T → Bool) :
    (∑ w, pinnedBlockWeight J g S T U w u v) = blockWeight J g S T u v := by
  unfold pinnedBlockWeight blockWeight
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hs : (fun x : ↥S => σ x.val) = u <;>
    by_cases ht : (fun y : ↥T => σ y.val) = v <;> simp [hs, ht]

/-- The two sides are independent once the spins on a separating set
are specified. No sign condition on the couplings is used. -/
theorem pinnedBlockWeight_mul_part (h : Separates J S U T) (w : ↥U → Bool)
    (u : ↥S → Bool) (v : ↥T → Bool) :
    pinnedBlockWeight J g S T U w u v * pinnedPart J g U w =
      blockWeight J g S U u w * blockWeight J g U T w v := by
  obtain ⟨X, hS, hT, hc⟩ := h
  rw [pinnedBlockWeight_eq_weightSum, blockWeight_eq_weightSum, blockWeight_eq_weightSum]
  change _ * weightSum (mass J g) (patternEvent U w) = _
  apply weightSum_exchange g X
  · intro σ hσ τ hτ
    exact ⟨⟨splice_keep hS hσ.1, splice_pattern X hσ.2.2 hτ⟩,
      splice_pattern X hτ hσ.2.2, splice_take hT hσ.2.1⟩
  · intro σ hσ τ hτ
    exact ⟨⟨splice_keep hS hσ.1, splice_take hT hτ.2, splice_pattern X hσ.2 hτ.1⟩,
      splice_pattern X hτ.1 hσ.2⟩
  · intro σ hσ τ hτ i hi j hj
    rcases hc i hi j hj with hu | hu | hz
    · exact Or.inl (patternEvent_agree hσ.2.2 hτ hu)
    · exact Or.inr (Or.inl (patternEvent_agree hσ.2.2 hτ hu))
    · exact Or.inr (Or.inr hz)

/-- The Gibbs table factors through the separator, with reciprocal
one-block weights at the internal state. -/
theorem blockWeight_split (h : Separates J S U T) (u : ↥S → Bool) (v : ↥T → Bool) :
    blockWeight J g S T u v =
      ∑ w, blockWeight J g S U u w * (pinnedPart J g U w)⁻¹ * blockWeight J g U T w v := by
  rw [← sum_pinnedBlockWeight J g S U T u v]
  apply Finset.sum_congr rfl
  intro w _
  have hp := pinnedPart_pos J g U w
  field_simp
  exact pinnedBlockWeight_mul_part J g S U T h w u v

end UniqueCFT.Mixing
end

module

public import UniqueCFT.Entropy.SweepOrder
public import UniqueCFT.Entropy.Mutual.ExteriorDecay
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sweep an observed set from one conditioning window to a disjoint
one. The increases are nonnegative by exterior decoupling. Only the
selected roots are required to have distinct clocks. -/

@[expose] public section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open Finset Filter
open scoped Topology

variable {ι : Type*} [DecidableEq ι] {S : Finset ι → ℝ}
    {U B D A P Q : Finset ι} {clock : ι → ℝ} {H : ι → Finset ι}

theorem weak_pair (h : Submodular S) (he : ExteriorDecay S)
    (hB : Disjoint B D) (hU : Disjoint U D) (hUB : Disjoint U B) :
    0 ≤ S (B ∪ U) - S B + (S (D ∪ U) - S D) := by
  have ht := (he (B ∪ U)).sub (he B)
  rw [sub_zero] at ht
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop (U ∪ D)] with T hT
  let W := T \ (B ∪ U)
  have hD : D ⊆ W := by
    intro i hi
    exact mem_sdiff.mpr ⟨hT (mem_union_right _ hi),fun hx => (mem_union.mp hx).elim
      (fun hh => disjoint_left.mp hB hh hi) (fun hh => disjoint_left.mp hU hh hi)⟩
  have h₁ : W ∩ (D ∪ U) = D := by
    ext i
    constructor
    · intro hx
      obtain ⟨hw,hx⟩ := mem_inter.mp hx
      exact (mem_union.mp hx).resolve_right (fun hu =>
        (mem_sdiff.mp hw).2 (mem_union_right _ hu))
    exact fun hi => mem_inter.mpr ⟨hD hi,mem_union_left _ hi⟩
  have h₂ : W ∪ (D ∪ U) = T \ B := by
    rw [←union_assoc,union_eq_left.mpr hD]
    ext i
    simp only [W,mem_union,Finset.mem_sdiff]
    constructor
    · rintro (⟨ht',hu⟩|hi)
      · exact ⟨ht',fun hb => hu (Or.inl hb)⟩
      exact ⟨hT (mem_union_left _ hi),disjoint_left.mp hUB hi⟩
    intro hi
    by_cases hu : i ∈ U
    · exact Or.inr hu
    exact Or.inl ⟨hi.1,not_or.mpr ⟨hi.2,hu⟩⟩
  have hh := h W (D ∪ U)
  rw [h₁,h₂] at hh
  unfold W at hh
  linarith only [hh]

def transfer (S : Finset ι → ℝ) (U B D P : Finset ι) :=
  S (B ∪ P) - S (D ∪ (U \ P))

theorem transfer_mono (h : Submodular S) (he : ExteriorDecay S)
    (hB : Disjoint B D) (hU : Disjoint U D) (hUB : Disjoint U B)
    (hp : P ⊆ Q) (hq : Q ⊆ U) :
    transfer S U B D P ≤ transfer S U B D Q := by
  have h₁ : Disjoint (B ∪ P) (D ∪ (U \ Q)) := by
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨hB,hUB.symm.mono_right sdiff_subset⟩,hU.mono_left (hp.trans hq),
      disjoint_left.mpr fun _ hi h' => (Finset.mem_sdiff.mp h').2 (hp hi)⟩
  have h₂ : Disjoint (Q \ P) (D ∪ (U \ Q)) := by
    rw [disjoint_union_right]
    exact ⟨hU.mono_left (sdiff_subset.trans hq),
      disjoint_left.mpr fun _ hi h' => (Finset.mem_sdiff.mp h').2 (Finset.mem_sdiff.mp hi).1⟩
  have h₃ : Disjoint (Q \ P) (B ∪ P) := by
    rw [disjoint_union_right]
    exact ⟨hUB.mono_left (sdiff_subset.trans hq),sdiff_disjoint⟩
  have ht := weak_pair h he h₁ h₂ h₃
  have hx : U \ Q ∪ Q \ P = U \ P := by
    ext i
    simp only [mem_union,Finset.mem_sdiff]
    have hi := @hp i
    have hj := @hq i
    tauto
  rw [union_assoc, union_assoc, union_sdiff_of_subset hp, hx] at ht
  unfold transfer
  linarith only [ht]

end UniqueCFT.Entropy.Sweep.Inner.Far

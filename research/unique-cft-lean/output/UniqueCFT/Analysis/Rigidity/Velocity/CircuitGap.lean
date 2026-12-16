module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSpan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An occupied path interval has a gap between consecutive occupied
positions whose total edge length is at least the average length per
occupied position. Zero length edges and repeated atoms are allowed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {N n a b : ℕ} {d : ℕ → ℝ}
    {z : ι → ℕ} {w : ι → ℝ}

theorem gap_choice (hd : ∀ k < n, 0 ≤ d k) (S : Finset ℕ)
    (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) (hn : b ≤ n) :
    ∃ l r : ℕ, l ∈ S ∧ r ∈ S ∧ a ≤ l ∧ l < r ∧ r ≤ b ∧
      (∀ j ∈ S, j ≤ l ∨ r ≤ j) ∧ span d a b ≤ (S.card : ℝ)*span d l r := by
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    let T := S.filter (fun j => a < j)
    have ht : b ∈ T := mem_filter.mpr ⟨hb,hab⟩
    have ht' : T.Nonempty := ⟨b,ht⟩
    let u := T.min' ht'
    obtain ⟨hu,hau⟩ := mem_filter.mp (T.min'_mem ht')
    have hub : u ≤ b := min'_le _ _ ht
    have hgap (j : ℕ) (hj : j ∈ S) : j ≤ a ∨ u ≤ j := by
      rcases le_or_gt j a with he|he
      · exact Or.inl he
      exact Or.inr (min'_le _ _ (mem_filter.mpr ⟨hj,he⟩))
    have hc : ((S.erase a).card : ℝ)+1 = S.card := by
      exact_mod_cast card_erase_add_one ha
    rcases hub.eq_or_lt with he|he
    · refine ⟨a,u,ha,hu,le_rfl,hau,hub,hgap,?_⟩
      rw [←he,←hc,add_mul,one_mul]
      exact le_add_of_nonneg_left
        (mul_nonneg (Nat.cast_nonneg _) (span_nonneg hd (hub.trans hn) a))
    obtain ⟨l,r,hl,hr,hul,hlr,hrb,hg,hf⟩ :=
      ih (S.erase a) (erase_ssubset ha) (mem_erase.mpr ⟨hau.ne',hu⟩)
        (mem_erase.mpr ⟨hab.ne',hb⟩) he
    rw [←span_add d (show a ≤ u from hau.le) hub,←hc]
    rcases le_total (span d a u) (span d l r) with h₁|h₁
    · refine ⟨l,r,mem_of_mem_erase hl,mem_of_mem_erase hr,hau.le.trans hul,hlr,hrb,?_,?_⟩
      · intro j hj
        by_cases hj' : j = a
        · exact Or.inl (hj' ▸ hau.le.trans hul)
        exact hg _ (mem_erase.mpr ⟨hj',hj⟩)
      rw [add_mul,one_mul]
      linarith only [hf,h₁]
    refine ⟨a,u,ha,hu,le_rfl,hau,hub,hgap,?_⟩
    rw [add_mul,one_mul,add_comm]
    exact add_le_add (hf.trans (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _))) le_rfl

theorem Span.gap (h : Span z w a b) (hd : ∀ k < n, 0 ≤ d k)
    (hs : size w ≤ N+1) (hab : a < b) (hn : b ≤ n) :
    ∃ l r : ℕ, (∃ i, w i ≠ 0 ∧ z i = l) ∧ (∃ i, w i ≠ 0 ∧ z i = r) ∧
      a ≤ l ∧ l < r ∧ r ≤ b ∧ (∀ i, w i ≠ 0 → z i ≤ l ∨ r ≤ z i) ∧
      span d a b ≤ ((N:ℝ)+1)*span d l r := by
  let S := (univ.filter fun i => w i ≠ 0).image z
  have he (j) : j ∈ S ↔ ∃ i, w i ≠ 0 ∧ z i = j := by
    simp [S]
  obtain ⟨l,r,hl,hr,ha,hg,hb,ho,hf⟩ :=
    gap_choice hd S ((he _).mpr h.left) ((he _).mpr h.right) hab hn
  refine ⟨l,r,(he _).mp hl,(he _).mp hr,ha,hg,hb,
    fun i hi => ho _ ((he _).mpr ⟨i,hi,rfl⟩),?_⟩
  have hc : S.card ≤ N+1 := card_image_le.trans hs
  exact hf.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
    (span_nonneg hd (hb.trans hn) _))

end UniqueCFT.Rigidity.Velocity.Circuit
end

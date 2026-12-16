module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitGap

/-! Restrict the weights to the two sides of an empty interval.
Each side loses at least one atom, including when several atoms
occupy either endpoint of the gap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {N n a b l r : ℕ} {d : ℕ → ℝ}
    {z : ι → ℕ} {w u : ι → ℝ}

private theorem fewer (hs : size w ≤ N+1) (h : ∀ i, u i ≠ 0 → w i ≠ 0)
    (he : ∃ i, w i ≠ 0 ∧ u i = 0) : size u ≤ N := by
  have hl : size u < size w := by
    apply card_lt_card
    constructor
    · exact fun i hi => mem_filter.mpr ⟨mem_univ i,h i (mem_filter.mp hi).2⟩
    obtain ⟨i,hw,hu⟩ := he
    exact fun hk => (mem_filter.mp (hk (mem_filter.mpr ⟨mem_univ i,hw⟩))).2 hu
  omega

theorem Span.partition (h : Span z w a b) (hw : ∀ i, 0 ≤ w i) (hs : size w ≤ N+1)
    (hl : ∃ i, w i ≠ 0 ∧ z i = l) (hr : ∃ i, w i ≠ 0 ∧ z i = r)
    (ha : a ≤ l) (hlr : l < r) (hb : r ≤ b)
    (hg : ∀ i, w i ≠ 0 → z i ≤ l ∨ r ≤ z i) :
    ∃ u v : ι → ℝ, w = u+v ∧ (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) ∧
      size u ≤ N ∧ size v ≤ N ∧ Span z u a l ∧ Span z v r b := by
  let u i := if z i ≤ l then w i else 0
  let v i := if z i ≤ l then 0 else w i
  have hu (i) : u i ≠ 0 ↔ w i ≠ 0 ∧ z i ≤ l := by
    unfold u
    by_cases hi : z i ≤ l <;> simp [hi]
  have hv (i) : v i ≠ 0 ↔ w i ≠ 0 ∧ l < z i := by
    unfold v
    by_cases hi : z i ≤ l
    · simp [hi,not_lt.mpr hi]
    simp [hi,lt_of_not_ge hi]
  obtain ⟨i₀,h₀,e₀⟩ := h.left
  obtain ⟨i₁,h₁,e₁⟩ := h.right
  obtain ⟨i₂,h₂,e₂⟩ := hl
  obtain ⟨i₃,h₃,e₃⟩ := hr
  refine ⟨u,v,?_,?_,?_,?_,?_,?_,?_⟩
  · funext i
    simp only [Pi.add_apply,u,v]
    split <;> simp
  · intro i
    unfold u
    split
    · exact hw i
    exact le_rfl
  · intro i
    unfold v
    split
    · exact le_rfl
    exact hw i
  · exact fewer hs (fun i hi => ((hu i).mp hi).1)
      ⟨i₁,h₁,ite_eq_right (by omega : ¬ z i₁ ≤ l)⟩
  · exact fewer hs (fun i hi => ((hv i).mp hi).1)
      ⟨i₀,h₀,ite_eq_left (by omega : z i₀ ≤ l)⟩
  · refine ⟨fun i hi => ?_,⟨i₀,(hu i₀).mpr ⟨h₀,by omega⟩,e₀⟩,
      ⟨i₂,(hu i₂).mpr ⟨h₂,e₂.le⟩,e₂⟩⟩
    obtain ⟨h₄,h₅⟩ := (hu i).mp hi
    exact ⟨(h.cover i h₄).1,h₅⟩
  refine ⟨fun i hi => ?_,⟨i₃,(hv i₃).mpr ⟨h₃,by omega⟩,e₃⟩,
    ⟨i₁,(hv i₁).mpr ⟨h₁,by omega⟩,e₁⟩⟩
  obtain ⟨h₄,h₅⟩ := (hv i).mp hi
  exact ⟨(hg i h₄).resolve_left h₅.not_ge,(h.cover i h₄).2⟩

end UniqueCFT.Rigidity.Velocity.Circuit
end

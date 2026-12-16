module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitPrefix
import Mathlib.Data.Finset.Max

/-! The occupied gaps partition every cut carrying a nonzero flow.
The same flow persists along the whole of each such gap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n k : ℕ} {z : ι → ℕ} {v : ι → E} {w : ι → ℝ} {q r : ℕ × ℕ}

private theorem occupied {i : ι} (hi : w i ≠ 0) : z i ∈ sites z w :=
  mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩

theorem gap_unique {s : Finset ℕ} (hq : q ∈ gaps s) (hr : r ∈ gaps s)
    (hk : k ∈ Ico q.1 q.2) (hk' : k ∈ Ico r.1 r.2) : q = r := by
  obtain ⟨hq₀,_,hf⟩ := mem_filter.mp hq
  obtain ⟨hr₀,_,hg⟩ := mem_filter.mp hr
  obtain ⟨ha,hb⟩ := mem_product.mp hq₀
  obtain ⟨hc,hd⟩ := mem_product.mp hr₀
  obtain ⟨hl,hu⟩ := mem_Ico.mp hk
  obtain ⟨hl',hu'⟩ := mem_Ico.mp hk'
  exact Prod.ext
    (le_antisymm ((hg _ ha).resolve_right (hl.trans_lt hu').not_ge)
      ((hf _ hc).resolve_right (hl'.trans_lt hu).not_ge))
    (le_antisymm ((hf _ hd).resolve_left (hl.trans_lt hu').not_ge)
      ((hg _ hb).resolve_left (hl'.trans_lt hu).not_ge))

theorem gap_flow (hq : q ∈ gaps (sites z w)) (hk : k ∈ Ico q.1 q.2) :
    flow z v w k = flow z v w q.1 := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hk
  apply sum_congr rfl
  intro i _
  by_cases hi : w i = 0
  · simp [hi]
  rcases (mem_filter.mp hq).2.2 _ (occupied hi) with ht|ht
  · rw [ite_eq_left ht,ite_eq_left (ht.trans hl)]
  rw [ite_eq_right (hu.trans_le ht).not_ge,ite_eq_right ((hl.trans_lt hu).trans_le ht).not_ge]

theorem gap_of_flow (h : net v w = 0) (hf : flow z v w k ≠ 0) :
    ∃ q ∈ gaps (sites z w), k ∈ Ico q.1 q.2 := by
  let s := sites z w
  let l := s.filter fun i => i ≤ k
  let r := s.filter fun i => k < i
  have hl : l.Nonempty := by
    by_contra he
    apply hf
    apply sum_eq_zero
    intro i _
    by_cases hi : w i = 0
    · simp [hi]
    exact ite_eq_right (fun hk => he ⟨z i,mem_filter.mpr ⟨occupied hi,hk⟩⟩)
  have hr : r.Nonempty := by
    by_contra he
    apply hf
    refine Eq.trans ?_ h
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : w i = 0
    · simp [hi]
    exact ite_eq_left (le_of_not_gt fun hk => he ⟨z i,mem_filter.mpr ⟨occupied hi,hk⟩⟩)
  obtain ⟨ha,hak⟩ := mem_filter.mp (l.max'_mem hl)
  obtain ⟨hb,hkb⟩ := mem_filter.mp (r.min'_mem hr)
  refine ⟨(l.max' hl,r.min' hr),mem_filter.mpr
    ⟨mem_product.mpr ⟨ha,hb⟩,hak.trans_lt hkb,?_⟩,mem_Ico.mpr ⟨hak,hkb⟩⟩
  intro j hj
  rcases le_or_gt j k with hj'|hj'
  · exact Or.inl (le_max' _ _ (mem_filter.mpr ⟨hj,hj'⟩))
  exact Or.inr (min'_le _ _ (mem_filter.mpr ⟨hj,hj'⟩))

theorem gap_telescope (hz : ∀ i, z i ≤ n) (h : net v w = 0)
    (g : ℕ → E → ℝ) (hg : ∀ k, g k 0 = 0) :
    (∑ q ∈ gaps (sites z w), ∑ k ∈ Ico q.1 q.2, g k (flow z v w q.1)) =
      ∑ k ∈ range n, g k (flow z v w k) := by
  have he (q : ℕ × ℕ) (hq : q ∈ gaps (sites z w)) :
      (∑ k ∈ Ico q.1 q.2, g k (flow z v w q.1)) =
        ∑ k ∈ range n, if k ∈ Ico q.1 q.2 then g k (flow z v w k) else 0 := by
    obtain ⟨i,_,hi⟩ := mem_image.mp (mem_product.mp (mem_filter.mp hq).1).2
    have hn : q.2 ≤ n := hi ▸ hz i
    have ht : (range n).filter (fun k => k ∈ Ico q.1 q.2) = Ico q.1 q.2 := by
      ext k
      rw [mem_filter,mem_range]
      exact and_iff_right_of_imp fun hk => (mem_Ico.mp hk).2.trans_le hn
    rw [← sum_filter,ht]
    exact sum_congr rfl fun k hk => congrArg (g k) (gap_flow hq hk).symm
  refine (sum_congr rfl he).trans ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  by_cases hf : flow z v w k = 0
  · simp [hf,hg]
  obtain ⟨q,hq,hk⟩ := gap_of_flow h hf
  rw [sum_eq_single_of_mem q hq,ite_eq_left hk]
  exact fun _ hr hr' => ite_eq_right fun hk' => hr' (gap_unique hr hq hk' hk)

end UniqueCFT.Rigidity.Velocity.Circuit
end

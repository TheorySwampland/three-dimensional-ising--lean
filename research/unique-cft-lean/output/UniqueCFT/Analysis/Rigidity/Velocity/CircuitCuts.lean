module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitAbel
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel

/-! The cuts of a balanced packet split into constant-flow intervals.
The signed work telescopes through each interval. The norm-weighted
sum of its chord lengths does not exceed its transport cost. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical RealInnerProductSpace

variable {E ι : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Finset ℕ} {q : ℕ × ℕ} {z : ι → ℕ} {v : ι → E} {w : ι → ℝ}
    {k n : ℕ}

theorem site_iff {a : ℕ} : a ∈ sites z w ↔ ∃ i, w i ≠ 0 ∧ z i = a := by
  simp [sites]

theorem gap_iff : q ∈ gaps s ↔ (q.1 ∈ s ∧ q.2 ∈ s) ∧ q.1 < q.2 ∧
    ∀ i ∈ s, i ≤ q.1 ∨ q.2 ≤ i := by
  rw [gaps,mem_filter,mem_product]

theorem gap_disjoint (s : Finset ℕ) :
    (gaps s : Set (ℕ × ℕ)).PairwiseDisjoint (fun q => Ico q.1 q.2) := by
  intro q hq r hr hne
  obtain ⟨⟨ha,hb⟩,_,h⟩ := gap_iff.mp hq
  obtain ⟨⟨hc,hd⟩,_,h'⟩ := gap_iff.mp hr
  refine disjoint_left.mpr fun j hj hj' => hne (Prod.ext ?_ ?_)
  · have hu := mem_Ico.mp hj
    have hv := mem_Ico.mp hj'
    have hx := h _ hc
    have hy := h' _ ha
    omega
  have hu := mem_Ico.mp hj
  have hv := mem_Ico.mp hj'
  have hx := h _ hd
  have hy := h' _ hb
  omega

theorem gap_covers (ha : ∃ i ∈ s, i ≤ k) (hb : ∃ j ∈ s, k < j) :
    k ∈ (gaps s).biUnion (fun q => Ico q.1 q.2) := by
  let L := s.filter (· ≤ k)
  let R := s.filter (k < ·)
  have hl : L.Nonempty := by simpa only [L,filter_nonempty_iff] using ha
  have hr : R.Nonempty := by simpa only [R,filter_nonempty_iff] using hb
  obtain ⟨ha',ha''⟩ := mem_filter.mp (L.max'_mem hl)
  obtain ⟨hb',hb''⟩ := mem_filter.mp (R.min'_mem hr)
  refine mem_biUnion.mpr ⟨(L.max' hl,R.min' hr),gap_iff.mpr
    ⟨⟨ha',hb'⟩,ha''.trans_lt hb'',?_⟩,mem_Ico.mpr ⟨ha'',hb''⟩⟩
  intro j hj
  rcases le_or_gt j k with h|h
  · exact Or.inl (le_max' _ _ (mem_filter.mpr ⟨hj,h⟩))
  exact Or.inr (min'_le _ _ (mem_filter.mpr ⟨hj,h⟩))

theorem flow_in_gap (v : ι → E) (hq : q ∈ gaps (sites z w))
    (hk : k ∈ Ico q.1 q.2) : flow z v w k = flow z v w q.1 := by
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : w i = 0
  · simp [hi]
  have h := (gap_iff.mp hq).2.2 _ (site_iff.mpr ⟨i,hi,rfl⟩)
  have ht := mem_Ico.mp hk
  simp only [show (z i ≤ k) ↔ (z i ≤ q.1) by omega]

theorem flow_off_gaps (h : net v w = 0)
    (hk : k ∉ (gaps (sites z w)).biUnion (fun q => Ico q.1 q.2)) :
    flow z v w k = 0 := by
  by_cases ha : ∃ i ∈ sites z w, i ≤ k
  · have hb (i) (hi : w i ≠ 0) : z i ≤ k :=
      le_of_not_gt fun ht => hk (gap_covers ha ⟨_,site_iff.mpr ⟨i,hi,rfl⟩,ht⟩)
    refine Eq.trans ?_ h
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : w i = 0
    · simp [hi]
    exact ite_eq_left (hb i hi)
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : w i = 0
  · simp [hi]
  exact ite_eq_right (fun hh => ha ⟨_,site_iff.mpr ⟨i,hi,rfl⟩,hh⟩)

theorem cut_interval_sum (hz : ∀ i, z i ≤ n) (h : net v w = 0)
    (g : ℕ → E → ℝ) (hg : ∀ j, g j 0 = 0) :
    (∑ q ∈ gaps (sites z w), ∑ j ∈ Ico q.1 q.2, g j (flow z v w q.1)) =
      ∑ j ∈ range n, g j (flow z v w j) := by
  have hs : (gaps (sites z w)).biUnion (fun q => Ico q.1 q.2) ⊆ range n := by
    intro j hj
    obtain ⟨q,hq,hj⟩ := mem_biUnion.mp hj
    obtain ⟨i,_,hi⟩ := site_iff.mp (gap_iff.mp hq).1.2
    exact mem_range.mpr ((mem_Ico.mp hj).2.trans_le (hi ▸ hz i))
  rw [← sum_subset hs (f := fun j => g j (flow z v w j)) (fun j _ hj =>
    by rw [flow_off_gaps h hj,hg]),sum_biUnion (gap_disjoint _)]
  exact sum_congr rfl fun q hq => sum_congr rfl fun j hj =>
    congrArg (g j) (flow_in_gap v hq hj).symm

omit [InnerProductSpace ℝ E] in
theorem chord_sum (p : ℕ → E) (hq : q ∈ gaps s) :
    ∑ j ∈ Ico q.1 q.2, (p (j+1)-p j) = p q.2-p q.1 := by
  rw [sum_Ico_eq_sub _ (gap_iff.mp hq).2.1.le,sum_range_sub p,sum_range_sub p]
  abel

theorem cut_interval_cost (hz : ∀ i, z i ≤ n) (h : net v w = 0) (p : ℕ → E) :
    (∑ q ∈ gaps (sites z w), ‖p q.2-p q.1‖ * ‖flow z v w q.1‖) ≤
      cost (fun i => ‖p (i+1)-p i‖) n z v w := by
  unfold cost
  rw [← cut_interval_sum hz h (fun i a => ‖p (i+1)-p i‖ * ‖a‖) (by simp)]
  refine sum_le_sum fun q hq => ?_
  rw [←sum_mul,←chord_sum p hq]
  exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)

theorem gap_work (hz : ∀ i, z i ≤ n) (h : net v w = 0) (p : ℕ → E) :
    (∑ q ∈ gaps (sites z w), gapWork p z v w q) =
      ∑ i ∈ range n, ⟪flow z v w i,p (i+1)-p i⟫ := by
  rw [← cut_interval_sum hz h (fun i a => ⟪a,p (i+1)-p i⟫) (by simp)]
  exact sum_congr rfl fun q hq => by rw [gapWork,←inner_sum,chord_sum p hq]

end UniqueCFT.Rigidity.Velocity.Circuit
end

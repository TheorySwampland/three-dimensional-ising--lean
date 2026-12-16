module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitMatch
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Positivity

/-! Split the full weight of each atom among its matched pairs.
An atom with zero scalar charge keeps its entire weight in a singleton.
Every packet has exactly zero projected charge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {M : ι → ι → ℝ} {f : ι → ℝ}

private def packet (M : ι → ι → ℝ) (f : ι → ℝ) : ι ⊕ ι × ι → ι → ℝ
  | .inl i, k => if k = i then if f k = 0 then 1 else 0 else 0
  | .inr (i,j), k => (if k = i then M i j / |f k| else 0) +
      (if k = j then M i j / |f k| else 0)

omit [Fintype ι] in
private theorem atom_single (i k : ι) (h : packet M f (.inl i) k ≠ 0) : k = i := by
  by_contra he
  exact h (by simp [packet,he])

omit [Fintype ι] in
private theorem atom_pair (i j k : ι) (h : packet M f (.inr (i,j)) k ≠ 0) : k = i ∨ k = j := by
  by_contra! he
  exact h (by simp [packet,he.1,he.2])

private theorem packet_size (s : ι ⊕ ι × ι) : size (packet M f s) ≤ 2 := by
  cases s with
  | inl i =>
    refine le_trans (card_le_card (t := ({i} : Finset ι)) ?_) (by simp)
    exact fun k hk => mem_singleton.mpr (atom_single _ _ (mem_filter.mp hk).2)
  | inr p =>
    obtain ⟨i,j⟩ := p
    refine le_trans (card_le_card (t := ({i,j} : Finset ι)) ?_) card_le_two
    exact fun k hk => mem_insert.mpr ((atom_pair _ _ _ (mem_filter.mp hk).2).imp_right
      mem_singleton.mpr)

private theorem paired_sign (hn : ∀ i j, 0 ≤ M i j)
    (hr : ∀ i, (∑ j, M i j) = (f i)⁺) (hc : ∀ j, (∑ i, M i j) = (-f j)⁺)
    {i j : ι} (h : 0 < M i j) : 0 < f i ∧ f j < 0 := by
  have hr' : 0 < (f i)⁺ :=
    h.trans_le ((single_le_sum (f := M i) (fun t _ => hn i t) (mem_univ j)).trans_eq (hr i))
  have hc' : 0 < (-f j)⁺ :=
    h.trans_le ((single_le_sum (f := fun t => M t j) (fun t _ => hn t j)
      (mem_univ i)).trans_eq (hc j))
  exact ⟨posPart_pos_iff.mp hr',neg_pos.mp (posPart_pos_iff.mp hc')⟩

private theorem packet_net (hn : ∀ i j, 0 ≤ M i j)
    (hr : ∀ i, (∑ j, M i j) = (f i)⁺) (hc : ∀ j, (∑ i, M i j) = (-f j)⁺)
    (s : ι ⊕ ι × ι) : net f (packet M f s) = 0 := by
  rcases s with i|⟨i,j⟩
  · apply sum_eq_zero
    intro k _
    by_cases h : f k = 0 <;> simp [packet,h]
  rcases (hn i j).eq_or_lt with h|h
  · simp [net,packet,←h]
  obtain ⟨hi,hj⟩ := paired_sign hn hr hc h
  simp only [net,packet,smul_eq_mul,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',
    mem_univ,ite_true,abs_of_pos hi,abs_of_neg hj]
  rw [div_neg,neg_mul,div_mul_cancel₀ _ hi.ne',div_mul_cancel₀ _ hj.ne,add_neg_cancel]

private theorem packet_sum
    (hr : ∀ i, (∑ j, M i j) = (f i)⁺) (hc : ∀ j, (∑ i, M i j) = (-f j)⁺)
    (k : ι) : ∑ s, packet M f s k = 1 := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [packet,sum_add_distrib]
  rw [sum_comm (f := fun i j => if k = i then M i j / |f k| else 0)]
  simp only [sum_ite_eq,mem_univ,ite_true,← sum_div,hr,hc,← add_div]
  rcases lt_trichotomy 0 (f k) with h|h|h
  · rw [ite_eq_right h.ne',abs_of_pos h,show (f k)⁺ = f k from sup_eq_left.mpr h.le,
      show (-f k)⁺ = 0 from sup_eq_right.mpr (neg_nonpos.mpr h.le),
      zero_add,add_zero,div_self h.ne']
  · simp [←h]
  rw [ite_eq_right h.ne,abs_of_neg h,show (f k)⁺ = 0 from sup_eq_right.mpr h.le,
    show (-f k)⁺ = -f k from sup_eq_left.mpr (neg_nonneg.mpr h.le),zero_add,zero_add,
    div_self (neg_ne_zero.mpr h.ne)]

theorem packets (hn : ∀ i j, 0 ≤ M i j)
    (hr : ∀ i, (∑ j, M i j) = (f i)⁺) (hc : ∀ j, (∑ i, M i j) = (-f j)⁺) :
    ∃ u : ι ⊕ ι × ι → ι → ℝ, (∀ s i, 0 ≤ u s i) ∧ (∀ i, ∑ s, u s i = 1) ∧
      (∀ s, size (u s) ≤ 2) ∧ (∀ s, net f (u s) = 0) ∧
      (∀ i k, u (.inl i) k ≠ 0 → k = i) ∧
      (∀ i j k, u (.inr (i,j)) k ≠ 0 → k = i ∨ k = j) ∧
      ∀ i j, u (.inr (i,j)) j * |f j| ≤ M i j := by
  refine ⟨packet M f,?_,packet_sum hr hc,packet_size,packet_net hn hr hc,
    atom_single,atom_pair,?_⟩
  · rintro (i|⟨i,j⟩) k
    · simp only [packet]
      exact ite_nonneg (ite_nonneg zero_le_one le_rfl) le_rfl
    have h := div_nonneg (hn i j) (abs_nonneg (f k))
    exact add_nonneg (ite_nonneg h le_rfl)
      (ite_nonneg h le_rfl)
  intro i j
  rcases (hn i j).eq_or_lt with h|h
  · simp [packet,←h]
  obtain ⟨hi,hj⟩ := paired_sign hn hr hc h
  have he : j ≠ i := fun hj' => hj.asymm (hj' ▸ hi)
  simp [packet,he,div_mul_cancel₀ _ (abs_pos.mpr hj.ne).ne']

end UniqueCFT.Rigidity.Velocity.Circuit
end

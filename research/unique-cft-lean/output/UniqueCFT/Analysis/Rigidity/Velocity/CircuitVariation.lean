module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitResidual
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitTelescope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rate changes in a balanced packet are paid only on the ends
of its occupied gaps. A different reference rate may be chosen
at every vertex. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical RealInnerProductSpace

private theorem starts {s : Finset ℕ} (hs : s.Nonempty) :
    (gaps s).image Prod.fst = s.erase (s.max' hs) := by
  ext i
  constructor
  · rintro hi
    obtain ⟨⟨a,b⟩,hm,rfl⟩ := mem_image.mp hi
    obtain ⟨he,hab,_⟩ := mem_filter.mp hm
    obtain ⟨ha,hb⟩ := mem_product.mp he
    exact mem_erase.mpr ⟨(hab.trans_le (le_max' _ b hb)).ne,ha⟩
  intro hi
  obtain ⟨hn,hm⟩ := mem_erase.mp hi
  let t := s.filter fun j => i < j
  have ht : t.Nonempty := ⟨s.max' hs,mem_filter.mpr ⟨s.max'_mem hs,
    lt_of_le_of_ne (le_max' _ i hm) hn⟩⟩
  obtain ⟨hj,hij⟩ := mem_filter.mp (t.min'_mem ht)
  refine mem_image.mpr ⟨(i,t.min' ht),mem_filter.mpr
    ⟨mem_product.mpr ⟨hm,hj⟩,hij,?_⟩,rfl⟩
  intro k hk
  exact or_iff_not_imp_left.mpr fun h => min'_le _ _ (mem_filter.mpr ⟨hk,lt_of_not_ge h⟩)

private theorem ends {s : Finset ℕ} (hs : s.Nonempty) :
    (gaps s).image Prod.snd = s.erase (s.min' hs) := by
  ext i
  constructor
  · intro hi
    obtain ⟨⟨a,b⟩,hm,rfl⟩ := mem_image.mp hi
    obtain ⟨he,hab,_⟩ := mem_filter.mp hm
    obtain ⟨ha,hb⟩ := mem_product.mp he
    exact mem_erase.mpr ⟨((min'_le _ a ha).trans_lt hab).ne',hb⟩
  intro hi
  obtain ⟨hn,hm⟩ := mem_erase.mp hi
  let t := s.filter fun j => j < i
  have ht : t.Nonempty := ⟨s.min' hs,mem_filter.mpr ⟨s.min'_mem hs,
    lt_of_le_of_ne (min'_le _ i hm) (Ne.symm hn)⟩⟩
  obtain ⟨hj,hji⟩ := mem_filter.mp (t.max'_mem ht)
  refine mem_image.mpr ⟨(t.max' ht,i),mem_filter.mpr
    ⟨mem_product.mpr ⟨hj,hm⟩,hji,?_⟩,rfl⟩
  intro k hk
  exact or_iff_not_imp_right.mpr fun h => le_max' t k (mem_filter.mpr ⟨hk,lt_of_not_ge h⟩)

theorem gaps_difference {s : Finset ℕ} (hs : s.Nonempty) (f : ℕ → ℝ) :
    ∑ q ∈ gaps s, (f q.1 - f q.2) = f (s.min' hs) - f (s.max' hs) := by
  have hu : Set.InjOn Prod.fst (gaps s : Set (ℕ × ℕ)) := by
    intro q hq r hr he
    have ht := (mem_filter.mp hq).2.1
    exact gap_unique hq hr (mem_Ico.mpr ⟨le_rfl,ht⟩)
      (by rw [he]; exact mem_Ico.mpr ⟨le_rfl,(mem_filter.mp hr).2.1⟩)
  have hv : Set.InjOn Prod.snd (gaps s : Set (ℕ × ℕ)) := by
    intro q hq r hr he
    have ht := (mem_filter.mp hq).2.1
    have hg := (mem_filter.mp hr).2.1
    exact gap_unique (k := q.2-1) hq hr (mem_Ico.mpr (by omega)) (mem_Ico.mpr (by omega))
  have h₁ := sum_image (f := f) hu
  have h₂ := sum_image (f := f) hv
  rw [sum_sub_distrib,←h₁,←h₂,starts hs,ends hs,
    sum_erase_eq_sub (s.max'_mem hs),sum_erase_eq_sub (s.min'_mem hs)]
  ring

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z : ι → ℕ} {J : ι → E} {p : ℕ → E} {w α : ι → ℝ}

def turnover (ρ h : ℕ → ℝ) (r : ℕ × ℕ → ℝ) (q : ℕ × ℕ) :=
  |(h q.1-r q)*ρ q.1| + |(h q.2-r q)*ρ q.2|

theorem weighted_work (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ α i)
    (hJ : net J w = 0) (hm : (∑ i, w i * ⟪J i,p (z i)⟫) = -(∑ i, w i * α i))
    (r : ℕ × ℕ → ℝ) (hr : ∀ q ∈ gaps (sites z w), 0 ≤ r q)
    (h : ℕ → ℝ) (hh : ∀ i, 0 ≤ h i) :
    -(∑ q ∈ gaps (sites z w), turnover (residual p z J w α) h r q) ≤
      ∑ q ∈ gaps (sites z w), r q * ⟪flow z J w q.1,p q.2-p q.1⟫ := by
  let ρ := residual p z J w α
  rcases (sites z w).eq_empty_or_nonempty with he|hs
  · simp [he,gaps]
  have ht : 0 ≤ ∑ q ∈ gaps (sites z w), (h q.1*ρ q.1-h q.2*ρ q.2) := by
    rw [gaps_difference hs (fun k => h k * ρ k)]
    unfold ρ
    rw [residual_last (k := (sites z w).max' hs) (fun k hk => le_max' _ k hk) hJ hm,mul_zero,sub_zero,
      residual_first (fun k hk => min'_le _ k hk)]
    exact mul_nonneg (hh _) (received_nonneg hw ha)
  rw [neg_le_iff_add_nonneg',←sum_add_distrib]
  refine ht.trans (sum_le_sum fun q hq => ?_)
  rw [residual_gap hq p J α,turnover]
  unfold ρ
  have hp := mul_nonneg (hr q hq) (received_nonneg (z := z) (k := q.2) hw ha)
  linarith only [hp,le_abs_self ((h q.1-r q)*residual p z J w α q.1),
    neg_le_abs ((h q.2-r q)*residual p z J w α q.2)]

end UniqueCFT.Rigidity.Velocity.Circuit
end

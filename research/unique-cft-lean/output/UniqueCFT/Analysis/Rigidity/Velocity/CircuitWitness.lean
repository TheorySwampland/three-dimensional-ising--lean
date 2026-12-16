module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitExtract
public import UniqueCFT.Analysis.Rigidity.Velocity.OrderedWork
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform sparse selection with both budgets. This uses just the
oriented partial sums and the nonnegativity of the prices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n m : ℕ} {u : Fin m → Fin (n+1) → ℝ} {p J : ℕ → E} {l : ℕ → ℝ}

theorem gains (hJ : ∀ k ≤ n, (∑ i ∈ range (k+1), J i) = l k • (p (k+1)-p k))
    (hl : l n = 0) (hu : ∀ i, ∑ j, u j i = 1) :
    (∑ j, gain p (fun i => J i) (u j)) = ∑ i ∈ range n, l i*‖p (i+1)-p i‖^2 := by
  have hh : ∑ i ∈ range (n+1), J i = 0 := by rw [hJ _ le_rfl,hl,zero_smul]
  simp only [gain,real_inner_smul_left,sum_neg_distrib]
  rw [full_sum hu (fun i => ⟪J i,p i⟫),current_work hh p,neg_neg]
  refine sum_congr rfl fun i hi => ?_
  rw [hJ _ (mem_range.mp hi).le,real_inner_smul_left,real_inner_self_eq_norm_sq]

theorem compact_gain (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ N : ℕ, ∃ B ≥ (1:ℝ), ∀ (p J : ℕ → E) (l s : ℕ → ℝ)
      (n : ℕ), (∀ k ≤ n, (∑ i ∈ range (k+1), J i) = l k • (p (k+1)-p k)) →
      l n = 0 → (∀ i, 0 ≤ l i) → (∀ i, 0 ≤ s i) →
      (∑ i ∈ range (n+1), s i) < (∑ i ∈ range n, l i*‖p (i+1)-p i‖^2) →
      ∃ u : Fin (n+1) → ℝ, CompactGain p (fun i => J i) u s N B := by
  obtain ⟨N,B,hB,h⟩ := compress E
  refine ⟨N,B+1,le_add_of_nonneg_left hB,?_⟩
  intro p J l s n hJ hl hℓ hs hprice
  let d := fun i => ‖p (i+1)-p i‖
  let v := fun i : Fin (n+1) => J i
  have hn : net v 1 = 0 := by rw [net_path J n,hJ _ le_rfl,hl,zero_smul]
  obtain ⟨m,u,hu,he,hsize,hzero,hcost⟩ := h d n Fin.val v 1
    (fun _ => norm_nonneg _) (fun i => Nat.le_of_lt_succ i.isLt) (fun _ => zero_le_one) hn
  have hg : (∑ j, gain p v (u j)) = ∑ i ∈ range n, l i*‖p (i+1)-p i‖^2 :=
    gains hJ hl he
  have ht : cost d n Fin.val v 1 = ∑ i ∈ range n, l i*‖p (i+1)-p i‖^2 := by
    rw [cost_path p J n,fare]
    refine sum_congr rfl fun i hi => ?_
    rw [hJ _ (mem_range.mp hi).le,norm_smul_of_nonneg (hℓ i)]
    ring
  obtain ⟨j,hj⟩ : ∃ j, cost d n Fin.val v (u j) + (∑ i, u j i * s i) <
      (B+1)*gain p v (u j) := by
    by_contra! hf
    have hs' := sum_le_sum (s := univ) fun j _ => hf j
    rw [sum_add_distrib,full_sum he s,← mul_sum,hg] at hs'
    rw [ht] at hcost
    linarith only [hs',hcost,hprice]
  have h₀ : 0 ≤ cost d n Fin.val v (u j) := gap_cost_nonneg p
  have h₁ : 0 ≤ ∑ i, u j i*s i :=
    sum_nonneg fun i _ => mul_nonneg (hu j i) (hs i)
  have hp := (add_nonneg h₀ h₁).trans_lt hj
  exact ⟨u j,hu j,hsize j,hzero j,pos_of_mul_pos_right hp (add_nonneg hB zero_le_one),
    (le_add_of_nonneg_right h₁).trans hj.le,(le_add_of_nonneg_left h₀).trans hj.le⟩

end UniqueCFT.Rigidity.Velocity.Circuit
end

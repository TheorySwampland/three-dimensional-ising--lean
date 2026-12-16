module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitBasic
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitMinimax
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FunProp

/-! Index the rows of a positive decomposition by allowed support
sets. The full space of such decompositions is compact and convex,
without uniqueness conditions on the row labels. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset Set
open scoped Classical

variable {ι κ E : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {v : ι → E} {w : ι → ℝ} {u : κ → ι → ℝ}

def rows (N : ℕ) (v : ι → E) (w : ι → ℝ) : Set (Finset ι → ι → ℝ) :=
  {f | (∀ s i, 0 ≤ f s i) ∧ (∀ i, ∑ s, f s i = w i) ∧
    (∀ s : Finset ι, ∀ i, ¬(s.card ≤ N ∧ i ∈ s) → f s i = 0) ∧
    ∀ s, net v (f s) = 0}

theorem rows_size {f : Finset ι → ι → ℝ} (hf : f ∈ rows N v w) (s : Finset ι) :
    size (f s) ≤ N := by
  by_cases hs : s.card ≤ N
  · apply le_trans _ hs
    apply Finset.card_le_card
    intro i hi
    exact of_not_not fun h => (mem_filter.mp hi).2 (hf.2.2.1 s i (fun h' => h h'.2))
  have he : f s = 0 := funext fun i => hf.2.2.1 s i (fun h => hs h.1)
  simp [he,size]

theorem rows_closed (N : ℕ) (v : ι → E) (w : ι → ℝ) : IsClosed (rows N v w) := by
  unfold rows
  simp only [Set.ofPred_and,Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun s => isClosed_iInter fun i =>
    isClosed_le continuous_const (by fun_prop)) ?_
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const) ?_
  refine IsClosed.inter (isClosed_iInter fun s => isClosed_iInter fun i =>
    isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const) ?_
  unfold net
  exact isClosed_iInter fun s => isClosed_eq (by fun_prop) continuous_const

theorem rows_compact (N : ℕ) (v : ι → E) (w : ι → ℝ) : IsCompact (rows N v w) := by
  let T := {f : Finset ι → ι → ℝ | ∀ s i, f s i ∈ Set.Icc 0 (w i)}
  have ht : IsCompact T := isCompact_pi_infinite fun _ =>
    isCompact_pi_infinite fun _ => isCompact_Icc
  refine ht.of_isClosed_subset (rows_closed N v w) fun f hf s i => ⟨hf.1 s i,?_⟩
  exact (single_le_sum (f := fun t => f t i) (fun t _ => hf.1 t i) (mem_univ s)).trans_eq
    (hf.2.1 i)

theorem rows_convex (N : ℕ) (v : ι → E) (w : ι → ℝ) : Convex ℝ (rows N v w) := by
  intro f hf g hg a b ha hb he
  refine ⟨fun s i => add_nonneg (mul_nonneg ha (hf.1 s i)) (mul_nonneg hb (hg.1 s i)),
    fun i => ?_,fun s i hi => ?_,fun s => ?_⟩
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,←mul_sum,hf.2.1,hg.2.1,
      ←add_mul,he,one_mul]
  · simp only [Pi.add_apply,Pi.smul_apply,hf.2.2.1 s i hi,hg.2.2.1 s i hi,smul_zero,add_zero]
  change net v (a • f s + b • g s) = 0
  rw [net_add,net_smul,net_smul,hf.2.2.2,hg.2.2.2,smul_zero,smul_zero,add_zero]

end UniqueCFT.Rigidity.Velocity.Circuit
end

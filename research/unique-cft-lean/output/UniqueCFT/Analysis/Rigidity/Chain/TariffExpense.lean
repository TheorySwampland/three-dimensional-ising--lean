module

public import UniqueCFT.Analysis.Rigidity.Chain.Decrease
public import Mathlib.Analysis.Calculus.Deriv.Add

/-! Sum the first variations of the edge fees on a short chain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain.Tariff

open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {β ε K : ℝ} {v : E → ℝ} {ω : Form E} {U : E → E}
    {n : ℕ} {p : ℕ → E}

theorem Decrease.expense_deriv (h : Decrease S β ε v ω U K)
    (hp : ∀ i ≤ n, p i ∈ S)
    (hs : ∀ i < n, short v 1 (p i) (p (i+1))) :
    ∃ a : ℝ, HasDerivAt (fun t : ℝ =>
      expense (fee β ε v) (fun i => p i - t • U (p i)) n) a 0 ∧
      a ≤ -(∑ i ∈ range n, K * (v (p i)+v (p (i+1))) * ‖p (i+1)-p i‖) := by
  induction n with
  | zero =>
    refine ⟨0,?_,by simp⟩
    simpa only [expense,range_zero,sum_empty] using hasDerivAt_const (0:ℝ) (0:ℝ)
  | succ n ih =>
    obtain ⟨a,ha,h₁⟩ := ih (fun i hi => hp i (Nat.le_succ_of_le hi))
      (fun i hi => hs i (Nat.lt_succ_of_lt hi))
    obtain ⟨b,hb,h₂⟩ := h.edgeCost _ (hp n (Nat.le_succ _)) _
      (hp _ le_rfl) (hs n (Nat.lt_succ_self _))
    refine ⟨a+b,?_,?_⟩
    · simpa only [expense,sum_range_succ] using! ha.fun_add hb
    rw [sum_range_succ,neg_add]
    exact add_le_add h₁ h₂

end UniqueCFT.Rigidity.Chain.Tariff
end

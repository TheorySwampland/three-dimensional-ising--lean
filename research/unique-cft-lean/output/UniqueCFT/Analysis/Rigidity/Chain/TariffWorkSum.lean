module

public import UniqueCFT.Analysis.Rigidity.Chain.Decrease
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

/-! First variation of the work along the moving polygon.
Contributions from a shared vertex cancel between its two edges. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain.Tariff

open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {β ε K : ℝ} {v : E → ℝ} {ω : Form E} {U : E → E} {n : ℕ} {p : ℕ → E}

theorem Decrease.work_deriv (h : Decrease S β ε v ω U K)
    (hp : ∀ i ≤ n,p i ∈ S) (hs : ∀ i < n,short v 1 (p i) (p (i+1))) :
    ∃ a : ℝ, HasDerivAt (fun t : ℝ => work ω (fun i => p i - t • U (p i)) n) a 0 ∧
      |a - ω (p 0) (U (p 0)) + ω (p n) (U (p n))| ≤
        ∑ i ∈ range n,K*(v (p i)+v (p (i+1)))*‖p (i+1)-p i‖ := by
  induction n with
  | zero =>
    refine ⟨0,?_,by simp⟩
    simpa only [work,range_zero,sum_empty] using hasDerivAt_const (0:ℝ) (0:ℝ)
  | succ n ih =>
    obtain ⟨a,ha,hA⟩ := ih (fun i hi => hp i (Nat.le_succ_of_le hi))
      (fun i hi => hs i (Nat.lt_succ_of_lt hi))
    obtain ⟨b,hb,hB⟩ := h.workCost _ (hp n (Nat.le_succ n)) _ (hp (n+1) le_rfl)
      (hs n (Nat.lt_succ_self n))
    refine ⟨a+b,?_,?_⟩
    · simp only [work,sum_range_succ]
      exact ha.add hb
    rw [sum_range_succ,show a+b-ω (p 0) (U (p 0))+ω (p (n+1)) (U (p (n+1))) =
        (a-ω (p 0) (U (p 0))+ω (p n) (U (p n)))+
        (b-ω (p n) (U (p n))+ω (p (n+1)) (U (p (n+1)))) by ring]
    exact (abs_add_le _ _).trans (add_le_add hA hB)

end UniqueCFT.Rigidity.Chain.Tariff
end

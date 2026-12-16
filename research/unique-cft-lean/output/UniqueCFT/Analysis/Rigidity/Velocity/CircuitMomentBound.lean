module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitMomentCurrent
import Mathlib.Tactic.Positivity

/-! The scale of the moment can be fixed before splitting. Only
edges carrying current need a radius bound, and the total transport
retains control of both coordinates after compression. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace Classical

theorem moment_split_bounded (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ (p J : ℕ → E) (l : ℕ → ℝ) (n : ℕ) (s : ℝ),
      (∀ k, (∑ i ∈ range (k+1), J i) = l k • (p (k+1)-p k)) → l n = 0 →
      0 < s → (∀ k < n, l k ≠ 0 → s*‖p k‖ ≤ 1) →
      let V := fun i : Fin (n+1) => momentLift p J l s i
      ∃ (m : ℕ) (u : Fin m → Fin (n+1) → ℝ),
        (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = 1) ∧ (∀ j, size (u j) ≤ N) ∧
        (∀ j, net V (u j) = 0) ∧
        (∑ j, cost (fun i => ‖p (i+1)-p i‖) n Fin.val V (u j)) ≤ C*fare p J n := by
  obtain ⟨N,C,hC,hcomp⟩ := compress (MomentSpace E)
  refine ⟨N,C*2,by positivity,?_⟩
  intro p J l n s hh hl hs hp V
  have hV : net V 1 = 0 := moment_lift_net hh hl
  obtain ⟨m,u,hu,he,hsize,hzero,hcost⟩ := hcomp (fun k => ‖p (k+1)-p k‖) n Fin.val V 1
    (fun _ => norm_nonneg _) (fun i => Nat.le_of_lt_succ i.isLt) (fun _ => zero_le_one) hV
  refine ⟨m,u,hu,he,hsize,hzero,?_⟩
  rw [mul_assoc]
  exact hcost.trans (mul_le_mul_of_nonneg_left (moment_lift_cost_active hh hs.le hp) hC)

end UniqueCFT.Rigidity.Velocity.Circuit
end

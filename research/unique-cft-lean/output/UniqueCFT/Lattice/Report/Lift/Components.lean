module

public import UniqueCFT.Lattice.Report.Lift.Derivative
import Mathlib.Tactic.Ring

/-! Separation of the gain response and the signed insertion of each
fine site. The equalities hold pointwise, before projection to the
limiting field law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open QFTModel.Ising3D Response.Block
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {i : P.menu.I} (K : Kernel P.menu.A) (L : Direction P i)
    (n : ℕ) (hn : 0 < n) (Δ α β : ℝ) (b : P.menu.A) (X : TemperedField)

theorem response_split :
    response K L n hn Δ α β b X =
      response K L n hn Δ α 0 b X + β * response K (0 : Direction P i) n hn Δ α 1 b X := by
  rw [response_eq,response_eq,response_zero,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem response_sites :
    response K L n hn Δ α β b X =
      (∑ j : Index n, ∑ x : Table n P.menu.A,
        L.val (x j) (fineShift n hn Δ j X) *
          (∏ k ∈ Finset.univ.erase j, (K (fineShift n hn Δ k X)).mass (x k)) *
          ((P.menu.rule i).block n α P.menu.mark x).mass b) +
      ∑ x : Table n P.menu.A, (∏ k : Index n, (K (fineShift n hn Δ k X)).mass (x k)) *
        (deriv (fun t => ((P.menu.rule i).block n t P.menu.mark x).mass b) α * β) := by
  rw [response_eq,Finset.sum_add_distrib]
  refine congrArg (· + _) ?_
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

theorem response_rows :
    response K L n hn Δ α 0 b X =
      ∑ j : Index n, ∑ x : Table n P.menu.A,
        L.val (x j) (fineShift n hn Δ j X) *
          (∏ k ∈ Finset.univ.erase j, (K (fineShift n hn Δ k X)).mass (x k)) *
          ((P.menu.rule i).block n α P.menu.mark x).mass b := by
  rw [response_eq]
  simp only [mul_zero,add_zero,Finset.sum_mul]
  exact Finset.sum_comm

theorem response_gain :
    response K (0 : Direction P i) n hn Δ α 1 b X =
      (product K n (fine n hn Δ X)).mean (fun x =>
        deriv (fun t => ((P.menu.rule i).block n t P.menu.mark x).mass b) α) := by
  rw [response_zero]
  simp only [mul_one]
  rfl

end UniqueCFT.Report.Lift
end

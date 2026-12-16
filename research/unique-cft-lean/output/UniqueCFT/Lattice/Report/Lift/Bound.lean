module

public import UniqueCFT.Lattice.Report.Lift.Derivative

/-! At a fixed block ratio the response is bounded uniformly in the
sampled field. The derivative of the gain is evaluated only on a finite
table of letter assignments. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open QFTModel.Ising3D Response.Block
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {i : P.menu.I} (K : Kernel P.menu.A) (L : Direction P i)
    (n : ℕ) (hn : 0 < n) (Δ α β : ℝ)

private theorem product_bound (X : TemperedField) (x : Table n P.menu.A)
    (S : Finset (Index n)) :
    |∏ j ∈ S, (K (fineShift n hn Δ j X)).mass (x j)| ≤ 1 := by
  rw [abs_of_pos (Finset.prod_pos fun _ _ => Law.positive _ _)]
  exact Finset.prod_le_one₀ (fun _ _ => (Law.positive _ _).le) (fun _ _ => Law.le_one _ _)

theorem response_bounded :
    ∃ C : ℝ, ∀ b X, |response K L n hn Δ α β b X| ≤ C := by
  obtain ⟨m,hm⟩ := L.bounded
  let d := fun (b : P.menu.A) (x : Table n P.menu.A) =>
    deriv (fun t => ((P.menu.rule i).block n t P.menu.mark x).mass b) α * β
  let M := fun b => ∑ x, ((∑ _ : Index n, |m|) + |d b x|)
  refine ⟨∑ b, |M b|,fun b X => ?_⟩
  refine le_trans ?_ ((le_abs_self (M b)).trans (Finset.single_le_sum (fun b _ => abs_nonneg (M b))
    (Finset.mem_univ b)))
  rw [response_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  refine add_le_add ((mul_le_of_le_one_right (abs_nonneg _) ?_).trans ?_)
    (mul_le_of_le_one_left (abs_nonneg _) (product_bound K n hn Δ X x _))
  · rw [abs_of_pos (Law.positive _ _)]
    exact Law.le_one _ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (product_bound K n hn Δ X x _)).trans
    ((hm _ _).trans (le_abs_self _))

end UniqueCFT.Report.Lift
end

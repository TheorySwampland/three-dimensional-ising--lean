module

public import UniqueCFT.Analysis.Rigidity.Velocity.Current
import Mathlib.Tactic.Abel

/-! Summation by parts on arbitrary ordered vector charges. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem current_work {J : ℕ → E} {n : ℕ} (hJ : (∑ i ∈ range (n+1), J i) = 0)
    (V : ℕ → E) :
    (∑ i ∈ range (n+1), ⟪J i,V i⟫) =
    -∑ i ∈ range n, ⟪∑ j ∈ range (i+1), J j,V (i+1)-V i⟫ := by
  let q := fun i => ∑ j ∈ range i, J j
  have ht (i) : ⟪J i,V i⟫ + ⟪q (i+1),V (i+1)-V i⟫ =
      ⟪q (i+1),V (i+1)⟫ - ⟪q i,V i⟫ := by
    rw [inner_sub_right,show q (i+1) = q i+J i from sum_range_succ J i,inner_add_left,
      inner_add_left]
    abel
  have hs := sum_congr (s₁ := range (n+1)) rfl fun i _ => ht i
  rw [sum_add_distrib,sum_range_sub (fun i => ⟪q i,V i⟫),show q 0 = 0 by simp [q],
    show q (n+1) = 0 from hJ,inner_zero_left,inner_zero_left,sub_zero] at hs
  rw [sum_range_succ (fun i => ⟪q (i+1),V (i+1)-V i⟫),show q (n+1) = 0 from hJ,
    inner_zero_left,add_zero] at hs
  exact eq_neg_of_add_eq_zero_left hs

end UniqueCFT.Rigidity.Velocity
end

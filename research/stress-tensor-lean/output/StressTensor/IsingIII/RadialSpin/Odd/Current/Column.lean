module

public import StressTensor.Unitarity.Action
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-! The action on the two indices of a symmetric traceless tensor
makes each column a null vector for the energy-three Gram form. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open StressTensor.Unitarity StressTensor.Unitarity.Angular

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem column_null (A : Angular E) (V : Fin 3 → Fin 3 → E)
    (hs : ∀ i j, V i j = V j i) (ht : ∑ i, V i i = 0)
    (hX : ∀ k l, A.X (V k l) = slot 0 1 k (fun r => V r l) + slot 0 1 l (V k))
    (hY : ∀ k l, A.Y (V k l) = slot 0 2 k (fun r => V r l) + slot 0 2 l (V k))
    (hZ : ∀ k l, A.Z (V k l) = slot 1 2 k (fun r => V r l) + slot 1 2 l (V k))
    (j : Fin 3) :
    let v : Row E := (V 0 j, V 1 j, V 2 j)
    3 * pair v v + pair v (A.L v) = 0 := by
  intro v
  rw [Fin.sum_univ_three] at ht
  have h₂ := eq_neg_of_add_eq_zero_right ht
  have he : A.L v + (3 : ℝ) • v = 0 := by
    unfold v
    fin_cases j <;> ext <;>
      simp [Angular.L_apply, hX, hY, hZ, slot, hs 1 0, hs 2 0, hs 2 1, h₂] <;> module
  rw [add_comm, ← pair_smul_right, ← pair_add_right, he]
  simp [pair]

end StressTensor.IsingIII.RadialSpin.Odd
end

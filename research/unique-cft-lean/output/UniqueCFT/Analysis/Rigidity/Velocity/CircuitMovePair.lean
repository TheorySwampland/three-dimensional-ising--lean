module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitMatch
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSpan
import Mathlib.Tactic.Ring

/-! Move each matched pair to the first of its two designated atoms.
At a cut only the other atom has to move. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : ι → ℕ} {v : ι → E} {d : ℕ → ℝ} {n : ℕ}

private theorem move_two_cut {u : ι → ℝ} {i j : ι}
    (hs : ∀ t, u t ≠ 0 → t = i ∨ t = j)
    (k : ℕ) :
    ‖flow z v u k - (if z i ≤ k then net v u else 0)‖ =
      if (z i ≤ k ∧ k < z j) ∨ (z j ≤ k ∧ k < z i) then ‖u j • v j‖ else 0 := by
  have he : flow z v u k - (if z i ≤ k then net v u else 0) =
      ∑ t, ((if z t ≤ k then u t • v t else 0) - (if z i ≤ k then u t • v t else 0)) := by
    rw [sum_sub_distrib]
    by_cases h : z i ≤ k <;> simp only [h,↓reduceIte,net,flow,sum_const_zero]
  rw [he,sum_eq_single j]
  · by_cases hi : z i ≤ k <;> by_cases hj : z j ≤ k <;>
      simp [hi,hj,←not_le]
  · intro t _ ht
    by_cases h : u t = 0
    · simp [h]
    rw [(hs _ h).resolve_right ht,sub_self]
  exact fun h => (h (mem_univ j)).elim

theorem move_pairs {f : ι → ℝ} {M : ι → ι → ℝ} {u : ι × ι → ι → ℝ}
    (hd : ∀ k < n, 0 ≤ d k)
    (hM : ∀ k : ℕ,
      (∑ i, ∑ j, if (z i ≤ k ∧ k < z j) ∨ (z j ≤ k ∧ k < z i) then M i j else 0) =
        |∑ i, if z i ≤ k then f i else 0|)
    (hs : ∀ i j t, u (i,j) t ≠ 0 → t = i ∨ t = j)
    (hm : ∀ i j, ‖u (i,j) j • v j‖ ≤ 2 * M i j) :
    (∑ t : ι × ι, move d n z v (u t) (z t.1)) ≤ 2 * cost d n z f 1 := by
  unfold move cost
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [←mul_sum,mul_left_comm 2]
  refine mul_le_mul_of_nonneg_left ?_ (hd _ (mem_range.mp hk))
  have h₀ : ‖flow z f 1 k‖ = |∑ i, if z i ≤ k then f i else 0| := by
    simp only [flow,Pi.one_apply,one_smul,Real.norm_eq_abs]
  rw [h₀,←hM k,Fintype.sum_prod_type,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [move_two_cut (hs i j)]
  split
  · exact hm i j
  rw [mul_zero]

end UniqueCFT.Rigidity.Velocity.Circuit
end

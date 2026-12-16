module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Different coordinates may decrease at different rates. Parseval's
identity converts their common bounds into both radial decrease and a
bound for the full velocity in the original inner product norm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] {x v : E} {C : ℝ}

theorem coordinate_control (b : OrthonormalBasis ι ℝ E) (hc : 1 ≤ C)
    (h : ∀ i, ∃ k ∈ Icc (1:ℝ) C, ⟪b i,v⟫ = -k*⟪b i,x⟫) :
    ⟪x,v⟫ ≤ -‖x‖^2 ∧ ‖v‖ ≤ C*‖x‖ := by
  constructor
  · rw [← b.sum_inner_mul_inner x v,← b.sum_sq_inner_right x,← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨k,hk,he⟩ := h i
    rw [real_inner_comm (b i) x,he]
    linarith only [le_mul_of_one_le_left (sq_nonneg ⟪b i,x⟫) hk.1]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (zero_le_one.trans hc) (norm_nonneg _))).mp
  rw [← b.sum_sq_inner_right v,mul_pow,← b.sum_sq_inner_right x,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨k,hk,he⟩ := h i
  rw [he,mul_pow,neg_sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hk.1) hk.2 2)
    (sq_nonneg _)

end UniqueCFT.Rigidity.Velocity
end

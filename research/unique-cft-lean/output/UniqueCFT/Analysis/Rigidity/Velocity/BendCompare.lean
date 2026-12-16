module

public import UniqueCFT.Analysis.Rigidity.Velocity.Bend
import Mathlib.Tactic.Linarith

/-! Compare an admissible test on the vertices with a monotone
test on the edges, charging only the difference against the bend. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → ℝ} {p : ℕ → E} {l b a r : ℕ → ℝ} {n : ℕ} {C m : ℝ}

theorem bend_compare (hl : l n = 0) (hℓ : ∀ i, 0 ≤ l i)
    (hb : ∀ i, 0 ≤ b i) (ha : ∀ i, 0 ≤ a i)
    (V U : ℕ → E) (hV : ∀ i ≤ n, V i ∈ body F C (p i))
    (he : ∀ i ≤ n, ‖U i-V i‖ ≤ r i)
    (hU : ∀ i < n, m*‖p (i+1)-p i‖^2 ≤ ⟪p (i+1)-p i,U (i+1)-U i⟫) :
    m*(∑ i ∈ range n, l i*‖p (i+1)-p i‖^2) + (∑ i ∈ range (n+1), a i*‖p i‖^2) ≤
      C*defect F p l b a n + ∑ i ∈ range (n+1), r i*‖bend p l i‖ := by
  have hm : m*(∑ i ∈ range n, l i*‖p (i+1)-p i‖^2) ≤
      ∑ i ∈ range (n+1), ⟪bend p l i,U i⟫ := by
    rw [bend_sum p U hl,mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hU i (mem_range.mp hi)) (hℓ i)
  apply (add_le_add_left hm _).trans
  rw [defect,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  obtain ⟨hn,hp,hf⟩ := hV i hi'
  have hu := (real_inner_le_norm (force F p l b a i) (V i)).trans
    (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
  change ⟪bend p l i + b i • gradient F (p i) + a i • p i,V i⟫ ≤ _ at hu
  rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    inner_gradient_left] at hu
  have ht := (real_inner_le_norm (bend p l i) _).trans
    (mul_le_mul_of_nonneg_left (he i hi') (norm_nonneg _))
  rw [inner_sub_right] at ht
  linarith only [hu,ht,mul_le_mul_of_nonneg_left hp (ha i),mul_nonneg (hb i) hf]

end UniqueCFT.Rigidity.Velocity
end

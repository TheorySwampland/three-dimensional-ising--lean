module

public import UniqueCFT.Analysis.Rigidity.Velocity.Reversal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! The combined gradient, radial and defect charges have zero sum.
Their ordered partial sums are exactly the oriented edge tensions,
so the cost of moving these charges along the path equals the edge
energy. No lower bound on the edge lengths is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def fare (p J : ℕ → E) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, ‖p (i+1)-p i‖ * ‖∑ j ∈ range (i+1), J j‖

variable [FiniteDimensional ℝ E]

def current (F : E → ℝ) (p : ℕ → E) (l b a : ℕ → ℝ) (i : ℕ) : E :=
  b i • gradient F (p i) + a i • p i - force F p l b a i

theorem current_sum (F : E → ℝ) (p : ℕ → E) (l b a : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ range (k+1), current F p l b a i) = l k • (p (k+1)-p k) := by
  induction k with
  | zero =>
    rw [sum_range_one,current,force,ite_eq_left rfl]
    abel
  | succ k ih =>
    rw [sum_range_succ,ih,current,force,ite_eq_right (Nat.succ_ne_zero k),Nat.succ_sub_one]
    abel

theorem current_zero (F : E → ℝ) (p : ℕ → E) {l : ℕ → ℝ} (b a : ℕ → ℝ) {n : ℕ}
    (hl : l n = 0) : (∑ i ∈ range (n+1), current F p l b a i) = 0 := by
  rw [current_sum,hl,zero_smul]

theorem fare_current (F : E → ℝ) (p : ℕ → E) {l : ℕ → ℝ} (b a : ℕ → ℝ)
    (hℓ : ∀ i, 0 ≤ l i) (n : ℕ) :
    fare p (current F p l b a) n = ∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2 := by
  unfold fare
  apply sum_congr rfl
  intro i _
  rw [current_sum,norm_smul_of_nonneg (hℓ i)]
  ring

omit [FiniteDimensional ℝ E] in
theorem fare_projection (p J : ℕ → E) (n : ℕ) (e : E) :
    (∑ i ∈ range n, ‖p (i+1)-p i‖ * |∑ j ∈ range (i+1), ⟪e,J j⟫|) ≤
      ‖e‖ * fare p J n := by
  rw [fare,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← inner_sum,mul_left_comm ‖e‖]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (norm_nonneg _)

end UniqueCFT.Rigidity.Velocity
end

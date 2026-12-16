module

public import UniqueCFT.Analysis.Rigidity.Velocity.Halfspace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Exact affine tests, including translations and the antisymmetric
part of the gradient moment. The continuous linear operator can be
chosen after the positions and multipliers have been fixed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (F : E → ℝ) (p : ℕ → E) (b a : ℕ → ℝ) {l : ℕ → ℝ} {n : ℕ}
    (hl : l n = 0)

include hl

theorem stress_affine (A : E →L[ℝ] E) (v x : E) :
    |(∑ i ∈ range n, l i * ⟪p (i+1)-p i,A (p (i+1)-p i)⟫) +
    (∑ i ∈ range (n+1), ⟪b i • gradient F (p i) + a i • p i,A (p i-x) + v⟫)| ≤
    ∑ i ∈ range (n+1), (‖A‖ * ‖p i-x‖ + ‖v‖) * ‖force F p l b a i‖ := by
  let V := fun i => A (p i-x) + v
  have hd (i : ℕ) : V (i+1)-V i = A (p (i+1)-p i) := by
    unfold V
    rw [add_sub_add_right_eq_sub,← map_sub,sub_sub_sub_cancel_right]
  have he := test_eq F p b a hl V
  simp only [hd] at he
  unfold V at he
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((norm_add_le _ _).trans (add_le_add_left (A.le_opNorm _) _)) (norm_nonneg _)

theorem stress_linear (A : E →L[ℝ] E) :
    |(∑ i ∈ range n, l i * ⟪p (i+1)-p i,A (p (i+1)-p i)⟫) +
      (∑ i ∈ range (n+1), b i * fderiv ℝ F (p i) (A (p i))) +
      (∑ i ∈ range (n+1), a i * ⟪p i,A (p i)⟫)| ≤
    ‖A‖ * ∑ i ∈ range (n+1), ‖p i‖ * ‖force F p l b a i‖ := by
  have h := stress_affine F p b a hl A 0 0
  simpa only [sub_zero,add_zero,norm_zero,inner_add_left,real_inner_smul_left,
    inner_gradient_left,sum_add_distrib,add_assoc,Finset.mul_sum,mul_assoc] using h

theorem stress_positive (hℓ : ∀ i, 0 ≤ l i) (ha : ∀ i, 0 ≤ a i)
    (A : E →L[ℝ] E) (hA : ∀ x, 0 ≤ ⟪x,A x⟫) :
    (∑ i ∈ range (n+1), b i * fderiv ℝ F (p i) (A (p i))) ≤
    ‖A‖ * ∑ i ∈ range (n+1), ‖p i‖ * ‖force F p l b a i‖ := by
  refine le_trans ?_ ((le_abs_self _).trans (stress_linear F p b a hl A))
  exact (le_add_of_nonneg_left (sum_nonneg fun i _ => mul_nonneg (hℓ i) (hA _))).trans
    (le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (ha i) (hA _)))

theorem stress_skew (A : E →L[ℝ] E) (hA : ∀ x, ⟪x,A x⟫ = 0) :
    |∑ i ∈ range (n+1), b i * fderiv ℝ F (p i) (A (p i))| ≤
    ‖A‖ * ∑ i ∈ range (n+1), ‖p i‖ * ‖force F p l b a i‖ := by
  simpa only [hA,mul_zero,sum_const_zero,zero_add,add_zero] using
    stress_linear F p b a hl A

end UniqueCFT.Rigidity.Velocity
end

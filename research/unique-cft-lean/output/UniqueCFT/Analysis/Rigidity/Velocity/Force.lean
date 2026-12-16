module

public import UniqueCFT.Analysis.Rigidity.Chain.Speed
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The adjoint of the edge differences is the incoming tension
minus the outgoing tension. The other two terms are the gradients
of the observable and of half the squared radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} {p : ℕ → E} {l : ℕ → ℝ} {C : ℝ}

def force (F : E → ℝ) (p : ℕ → E) (l b a : ℕ → ℝ) (i : ℕ) : E :=
  (if i = 0 then 0 else l (i-1) • (p i-p (i-1))) - l i • (p (i+1)-p i) +
    b i • gradient F (p i) + a i • p i

omit [FiniteDimensional ℝ E] in
private theorem balance (hl : l n = 0) (p V : ℕ → E) :
    (∑ i ∈ range (n+1),
      ⟪(if i = 0 then 0 else l (i-1) • (p i-p (i-1))) - l i • (p (i+1)-p i),V i⟫) =
    ∑ i ∈ range n, l i * ⟪p (i+1)-p i,V (i+1)-V i⟫ := by
  let g (i : ℕ) := l i • (p (i+1)-p i)
  have he : (∑ i ∈ range (n+1), ⟪if i = 0 then 0 else l (i-1) • (p i-p (i-1)), V i⟫) =
      ∑ i ∈ range n, ⟪g i,V (i+1)⟫ := by
    rw [sum_range_succ']
    simp [g]
  have hf : (∑ i ∈ range (n+1), ⟪g i,V i⟫) = ∑ i ∈ range n, ⟪g i,V i⟫ := by
    rw [sum_range_succ]
    simp [g,hl]
  simp only [inner_sub_left,sum_sub_distrib]
  rw [he,show (∑ i ∈ range (n+1), ⟪l i • (p (i+1)-p i),V i⟫) = _ from hf,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by
    rw [← inner_sub_right,← inner_sub_left]
    exact real_inner_smul_left _ _ _

theorem force_sum (F : E → ℝ) (p : ℕ → E) (b a : ℕ → ℝ) (hl : l n = 0) (V : ℕ → E) :
    (∑ i ∈ range (n+1), ⟪force F p l b a i,V i⟫) =
      (∑ i ∈ range n, l i * ⟪p (i+1)-p i,V (i+1)-V i⟫) +
      (∑ i ∈ range (n+1), b i * fderiv ℝ F (p i) (V i)) +
      ∑ i ∈ range (n+1), a i * ⟪p i,V i⟫ := by
  simp only [force,inner_add_left,real_inner_smul_left,inner_gradient_left,sum_add_distrib,
    balance hl p V]

omit [FiniteDimensional ℝ E] in
theorem force_min (hC : 0 ≤ C) (p g : ℕ → E) :
    ∃ V : ℕ → E, (∀ i, ‖V i‖ ≤ C * ‖p i‖) ∧ ∀ n,
      (∑ i ∈ range n, ⟪g i,V i⟫) = -(C * ∑ i ∈ range n, ‖p i‖ * ‖g i‖) := by
  let V := fun i => -((C * ‖p i‖ / ‖g i‖) • g i)
  refine ⟨V,?_,?_⟩
  · intro i
    by_cases hz : g i = 0
    · simpa [V,hz] using (mul_nonneg hC (norm_nonneg (p i)))
    unfold V
    rw [norm_neg,
      norm_smul_of_nonneg (by positivity),div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
  intro m
  rw [Finset.mul_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hz : g i = 0
  · simp [hz]
  unfold V
  rw [inner_neg_right,real_inner_smul_self_right,← mul_assoc,div_mul_cancel₀ _
    (norm_ne_zero_iff.mpr hz),mul_assoc]

end UniqueCFT.Rigidity.Velocity
end

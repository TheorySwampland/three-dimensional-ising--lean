module

public import UniqueCFT.Analysis.Rigidity.Velocity.Semiconvex
public import UniqueCFT.Analysis.Rigidity.Velocity.MildUnit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The squared-length observation pays the square of the normalized
test gradient against any dual weights. In particular the estimate
is independent of the number of edges and of individual weights. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Finset
open scoped RealInnerProductSpace

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ E]
    {f : E → Y} {K C : ℝ} {S : Set E} {p : ℕ → E} {n : ℕ} {l b a : ℕ → ℝ}

theorem SemiconvexTest.stress (h : SemiconvexTest S f K)
    (hp : ∀ i ≤ n, p i ∈ S) (hl : l n = 0) (hn : ∀ i, 0 ≤ l i) (ha : ∀ i, 0 ≤ a i) :
    2*(∑ i ∈ range (n+1), b i*‖f (p i)‖*‖radialTest f (p i)‖^2) ≤
      K*defect (squared f) p l b a n + 2*K*(∑ i ∈ range n, l i*‖p (i+1)-p i‖^2) +
      K*(∑ i ∈ range (n+1), a i*‖p i‖^2) := by
  let V i := radialTest f (p i)
  let g := force (squared f) p l b a
  have hm (i : ℕ) (hi : i ≤ n) : ‖V i‖ ≤ K*‖p i‖ := h.size _ (hp i hi)
  have h₁ : (∑ i ∈ range (n+1), ⟪g i,V i⟫) ≤ K*defect (squared f) p l b a n := by
    rw [defect,mul_sum]
    apply sum_le_sum
    intro i hi
    exact (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
      (hm _ (Nat.le_of_lt_succ (mem_range.mp hi))) (norm_nonneg _)).trans_eq
      (by unfold g; ring))
  have h₂ : -(2*K)*(∑ i ∈ range n, l i*‖p (i+1)-p i‖^2) ≤
      ∑ i ∈ range n, l i*⟪p (i+1)-p i,V (i+1)-V i⟫ := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_left_comm]
    have he := mem_range.mp hi
    exact mul_le_mul_of_nonneg_left (h.lower _ (hp _ he.le) _ (hp _ he)) (hn _)
  have h₃ : (-K)*(∑ i ∈ range (n+1), a i*‖p i‖^2) ≤
      ∑ i ∈ range (n+1), a i*⟪p i,V i⟫ := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (ha i)
    have he := (real_inner_le_norm (p i) (-(V i))).trans
      (mul_le_mul_of_nonneg_left ((norm_neg _).le.trans (hm _ (Nat.le_of_lt_succ
        (mem_range.mp hi)))) (norm_nonneg _))
    rw [inner_neg_right] at he
    linarith only [he]
  have he : (∑ i ∈ range (n+1), b i*fderiv ℝ (squared f) (p i) (V i)) =
      2*(∑ i ∈ range (n+1), b i*‖f (p i)‖*‖radialTest f (p i)‖^2) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    simp only [V]
    rw [radialTest_derivative (h.smooth _ (hp _ (Nat.le_of_lt_succ (mem_range.mp hi)))),
      real_inner_self_eq_norm_sq]
    ring
  unfold g at h₁
  rw [force_sum _ _ _ _ hl,he] at h₁
  linarith only [h₁,h₂,h₃]

theorem SemiconvexTest.obstruction (h : SemiconvexTest S f K)
    (hc : 1 ≤ C) (hs : ¬ Chain.MildSpeed S (squared f) C) :
    ∃ (n : ℕ) (p : ℕ → E) (l b a : ℕ → ℝ), (∀ i ≤ n, p i ∈ S) ∧
      (∀ i, 0 ≤ l i) ∧ (∀ i, n ≤ i → l i = 0) ∧
      (∀ i, 0 ≤ b i) ∧ (∀ i, 0 ≤ a i) ∧
      (∑ i ∈ range (n+1), a i*‖p i‖^2) = 1 ∧
      C*defect (squared f) p l b a n + (∑ i ∈ range n, l i*‖p (i+1)-p i‖^2)/4 < 1/2 ∧
      (∑ i ∈ range (n+1), b i*‖f (p i)‖*‖radialTest f (p i)‖^2) ≤ 3*K := by
  obtain ⟨n,p,l,b,a,hp,hℓ,hl,hb,ha,he,ht⟩ := mild_unit (zero_le_one.trans hc) hs
  refine ⟨n,p,l,b,a,hp,hℓ,hl,hb,ha,he,ht,?_⟩
  have hu := h.stress (b := b) hp (hl n le_rfl) hℓ ha
  rw [he] at hu
  have hd : 0 ≤ defect (squared f) p l b a n := defect_nonneg
  have hk := h.nonneg
  have ht' := mul_le_mul_of_nonneg_left ht.le hk
  have hf := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hd hc) hk
  linarith only [hu,ht',hf,mul_nonneg hk hd,hk]

end UniqueCFT.Rigidity.Velocity
end

module

public import UniqueCFT.Analysis.Rigidity.Velocity.BranchEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A normalized obstruction has large transport expense in every
tree of prescribed depth, even with unrestricted branching and no
expense at an exact shared endpoint. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Branch

open Set Metric Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} {n m : ℕ} {F : E → ℝ} {C ε : ℝ}
    {U : Route S → E → E} {p : ℕ → E} {l b a : ℕ → ℝ}

theorem Fields.work (h : Fields S (logRule F C ε) m U) (he : 0 ≤ ε)
    (hv : ∀ q y, y ∈ S → U q y ∈ body F C y)
    (hp : ∀ i ≤ n, p i ∈ S) (hl : l n = 0) (hℓ : ∀ i, 0 ≤ l i)
    (hb : ∀ i, 0 ≤ b i) (ha : ∀ i, 0 ≤ a i) (q : ℕ → Route S) (d : ℕ → ℝ)
    (hc : ∀ i < n, Charge (q i) (q (i+1)) m (p i) (p (i+1)) (d i)) :
    (∑ i ∈ range n, l i*‖p (i+1)-p i‖^2) + (∑ i ∈ range (n+1), a i*‖p i‖^2) ≤
      C*defect F p l b a n + 4*ε*∑ i ∈ range n, l i*d i*‖p (i+1)-p i‖ := by
  let V (i : ℕ) := U (q i) (p i)
  have hg : ∀ i ≤ n, V i ∈ body F C (p i) := fun i hi => hv _ _ (hp i hi)
  have hf : (∑ i ∈ range (n+1), ⟪force F p l b a i,V i⟫) ≤ C*defect F p l b a n := by
    rw [defect,mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hh := (real_inner_le_norm (force F p l b a i) (V i)).trans
      (mul_le_mul_of_nonneg_left (hg i (Nat.le_of_lt_succ (mem_range.mp hi))).1 (norm_nonneg _))
    exact hh.trans_eq (by ring)
  have h₁ : 0 ≤ ∑ i ∈ range (n+1), b i*fderiv ℝ F (p i) (V i) :=
    sum_nonneg fun i hi => mul_nonneg (hb i) (hg i (Nat.le_of_lt_succ (mem_range.mp hi))).2.2
  have h₂ : (∑ i ∈ range (n+1), a i*‖p i‖^2) ≤ ∑ i ∈ range (n+1), a i*⟪p i,V i⟫ :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (hg i (Nat.le_of_lt_succ (mem_range.mp hi))).2.1 (ha i)
  have h₃ : (∑ i ∈ range n, l i*‖p (i+1)-p i‖^2) -
      4*ε*(∑ i ∈ range n, l i*d i*‖p (i+1)-p i‖) ≤
      ∑ i ∈ range n, l i*⟪p (i+1)-p i,V (i+1)-V i⟫ := by
    rw [mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    have hh := h.charged he (hp i hi'.le) (hp (i+1) hi') (hc i hi')
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hh (hℓ i))
  rw [force_sum F p b a hl V] at hf
  linarith only [hf,h₁,h₂,h₃]

theorem variation (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hε : 0 < ε) (m : ℕ) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), ∀ S ⊆ closedBall (0:E) r, ¬Chain.MildSpeed S F C →
      ∃ (n : ℕ) (p : ℕ → E) (l b a : ℕ → ℝ), (∀ i ≤ n, p i ∈ S) ∧
        (∀ i, 0 ≤ l i) ∧ (∀ i, n ≤ i → l i = 0) ∧
        (∀ i, 0 ≤ b i) ∧ (∀ i, 0 ≤ a i) ∧
        (∑ i ∈ range (n+1), a i*‖p i‖^2) = 1 ∧
        C * defect F p l b a n + (∑ i ∈ range n, l i*‖p (i+1)-p i‖^2)/4 < 1/2 ∧
        ∀ (q : ℕ → Route (closedBall (0:E) r)) (d : ℕ → ℝ),
          (∀ i < n, Charge (q i) (q (i+1)) m (p i) (p (i+1)) (d i)) →
          1/2 + 5/4*(∑ i ∈ range n, l i*‖p (i+1)-p i‖^2) <
            4*ε*∑ i ∈ range n, l i*d i*‖p (i+1)-p i‖ := by
  obtain ⟨C,hC,r,hr,U,hU,hv⟩ := fields_ball hF hz hn hε m
  refine ⟨C,hC,r,hr,fun S hS hbad => ?_⟩
  obtain ⟨n,p,l,b,a,hp,hℓ,hl,hb,ha,hu,hd⟩ := mild_unit (zero_le_one.trans hC) hbad
  refine ⟨n,p,l,b,a,hp,hℓ,hl,hb,ha,hu,hd,fun q d hc => ?_⟩
  have ht := hU.work hε.le hv (fun i hi => hS (hp i hi)) (hl n le_rfl) hℓ hb ha q d hc
  rw [hu] at ht
  linarith only [ht,hd]

end UniqueCFT.Rigidity.Velocity.Branch
end

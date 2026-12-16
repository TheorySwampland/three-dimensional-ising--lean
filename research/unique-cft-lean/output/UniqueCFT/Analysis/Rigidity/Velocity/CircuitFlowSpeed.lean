module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitFlowPrice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Separate the transport price from the positive part of the current
logarithm jumps. The transport factor depends only on support size. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ}

def FlowCurrent (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  ∃ N : ℕ, ∃ B ≥ (0:ℝ), ∀ (F : E → ℝ) (p : ℕ → E) (l b a : ℕ → ℝ) (n : ℕ),
    l n = 0 → (∀ i, 0 ≤ l i) →
    let J := fun i : Fin (n+1) => current F p l b a i
    ∃ (m : ℕ) (u α : Fin m → Fin (n+1) → ℝ),
      (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = 1) ∧ (∀ j, size (u j) ≤ N) ∧
      (∀ j, net J (u j) = 0) ∧ (∀ j i, 0 ≤ α j i) ∧
      (∀ j, (∑ i, u j i * ⟪J i,p i⟫) = -(∑ i, u j i * α j i)) ∧
      (∑ j, cost (fun i => ‖p (i+1)-p i‖) n Fin.val J (u j)) ≤
        B * ∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2 ∧
      (∑ j, flowPrice p J (u j) (α j)) ≤ B * ∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2

theorem FlowCurrent.charge (h : FlowCurrent E) : ChargeCurrent E := by
  obtain ⟨N,B,hB,hh⟩ := h
  refine ⟨N,((N:ℝ)+3)*B,by positivity,?_⟩
  intro F p l b a n hl hℓ J
  obtain ⟨m,u,α,hu,hfull,hsize,hnet,hα,hm,hcost,hflow⟩ := hh F p l b a n hl hℓ
  let d := fun i => ‖p (i+1)-p i‖
  let f := fun j => cost d n Fin.val J (u j)
  refine ⟨m,u,fun j => ((size (u j):ℝ)+2) * f j + flowPrice p J (u j) (α j),
    hu,hfull,hsize,fun j => flow_packet (hu j) (hα j) (hnet j) (hm j),?_⟩
  have h₀ (j : Fin m) : 0 ≤ f j :=
    sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h₁ : (∑ j, ((size (u j):ℝ)+2) * f j) ≤ ((N:ℝ)+2) * ∑ j, f j := by
    rw [mul_sum]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (add_le_add_left (Nat.cast_le.mpr (hsize j)) _) (h₀ j)
  rw [sum_add_distrib]
  refine (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left hcost (by positivity))) hflow).trans ?_
  linarith only

theorem FlowCurrent.speed (h : FlowCurrent E) (hF : AnalyticAt ℝ F 0)
    (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), Chain.Speed (closedBall 0 r) F C :=
  h.charge.speed hF hz hn

end UniqueCFT.Rigidity.Velocity.Circuit
end

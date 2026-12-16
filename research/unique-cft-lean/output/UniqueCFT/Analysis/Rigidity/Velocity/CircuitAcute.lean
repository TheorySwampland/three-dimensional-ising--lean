module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitCurrent
import Mathlib.Tactic.Positivity

/-! A sparse decomposition with nonnegative projected current at
each cut. At a zero cut no constituent may carry current. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace

def Acute (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ {ι : Type} [Fintype ι]
    (d : ℕ → ℝ) (n : ℕ) (z : ι → ℕ) (v : ι → E) (w : ι → ℝ),
    (∀ k, 0 ≤ d k) → (∀ i, z i ≤ n) → (∀ i, 0 ≤ w i) → net v w = 0 →
    ∃ (m : ℕ) (u : Fin m → ι → ℝ), (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = w i) ∧
      (∀ j, size (u j) ≤ N) ∧ (∀ j, net v (u j) = 0) ∧
      (∑ j, cost d n z v (u j)) ≤ C * cost d n z v w ∧
      (∀ j k, k < n → flow z v w k = 0 → flow z v (u j) k = 0) ∧
      (∀ j k, k < n → 0 ≤ ⟪flow z v w k,flow z v (u j) k⟫)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem Acute.current (hs : Acute E) :
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ (F : E → ℝ) (p : ℕ → E) (l b a : ℕ → ℝ)
      (n : ℕ), l n = 0 → (∀ i, 0 ≤ l i) →
      let J := fun i : Fin (n+1) => Velocity.current F p l b a i
      ∃ (m : ℕ) (u : Fin m → Fin (n+1) → ℝ),
        (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = 1) ∧ (∀ j, size (u j) ≤ N) ∧
        (∀ j, net J (u j) = 0) ∧
        (∑ j, cost (fun i => ‖p (i+1)-p i‖) n Fin.val J (u j)) ≤
          C * ∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2 ∧
        ∀ j k, k < n → 0 ≤ ⟪flow Fin.val J (u j) k,p (k+1)-p k⟫ := by
  obtain ⟨N,C,hC,ht⟩ := hs
  refine ⟨N,C,hC,?_⟩
  intro F p l b a n hl hℓ J
  have hJ : net J 1 = 0 :=
    (net_path (Velocity.current F p l b a) n).trans (current_zero F p b a hl)
  obtain ⟨m,u,hu,hsum,hsize,hz,hk,he,hg⟩ := ht (fun i => ‖p (i+1)-p i‖) n Fin.val J 1
    (fun _ => norm_nonneg _) (fun i => Nat.le_of_lt_succ i.isLt) (fun _ => zero_le_one) hJ
  refine ⟨m,u,hu,hsum,hsize,hz,hk.trans_eq (congrArg (C * ·) ?_),?_⟩
  · exact (cost_path p (Velocity.current F p l b a) n).trans (fare_current F p b a hℓ n)
  intro j k hk'
  have hflow : flow Fin.val J 1 k = l k • (p (k+1)-p k) :=
    (flow_path (Velocity.current F p l b a) hk'.le).trans (current_sum _ _ _ _ _ _)
  rcases (hℓ k).eq_or_lt with h|h
  · rw [he j k hk' (by rw [hflow,← h,zero_smul]),inner_zero_left]
  have h₁ := hg j k hk'
  rw [hflow,real_inner_smul_left,real_inner_comm] at h₁
  exact nonneg_of_mul_nonneg_right h₁ h

end UniqueCFT.Rigidity.Velocity.Circuit
end

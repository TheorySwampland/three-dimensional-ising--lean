module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSparse
public import UniqueCFT.Analysis.Rigidity.Velocity.Current
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals

/-! Treat the combined nodal charge as one atom per vertex. Its
unit-weight transport cost is precisely the edge energy of the
original obstruction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n k : ℕ} {J : ℕ → E}

theorem net_path (J : ℕ → E) (n : ℕ) :
    net (fun i : Fin (n+1) => J i) 1 = ∑ i ∈ range (n+1), J i := by
  simp only [net,Pi.one_apply,one_smul,Fin.sum_univ_eq_sum_range]

theorem flow_path (J : ℕ → E) (hk : k ≤ n) :
    flow (Fin.val : Fin (n+1) → ℕ) (fun i => J i) 1 k = ∑ i ∈ range (k+1), J i := by
  simp only [flow,Pi.one_apply,one_smul]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ≤ k then J i else 0),← sum_filter]
  have he : (range (n+1)).filter (fun i => i ≤ k) = range (k+1) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [he]

theorem cost_path (p J : ℕ → E) (n : ℕ) :
    cost (fun i => ‖p (i+1)-p i‖) n Fin.val (fun i : Fin (n+1) => J i) 1 = fare p J n := by
  unfold cost fare
  exact sum_congr rfl fun k hk => by rw [flow_path J (mem_range.mp hk).le]

variable [FiniteDimensional ℝ E]

theorem Sparse.current (hs : Sparse E) :
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ (F : E → ℝ) (p : ℕ → E) (l b a : ℕ → ℝ)
      (n : ℕ), l n = 0 → (∀ i, 0 ≤ l i) →
      let J := fun i : Fin (n+1) => current F p l b a i
      ∃ (m : ℕ) (u : Fin m → Fin (n+1) → ℝ),
        (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = 1) ∧ (∀ j, size (u j) ≤ N) ∧
        (∀ j, net J (u j) = 0) ∧
        (∑ j, cost (fun i => ‖p (i+1)-p i‖) n Fin.val J (u j)) ≤
          C * ∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2 := by
  obtain ⟨N,C,hC,ht⟩ := hs
  refine ⟨N,C,hC,?_⟩
  intro F p l b a n hl hℓ J
  have hJ : net J 1 = 0 :=
    (net_path (Velocity.current F p l b a) n).trans (current_zero F p b a hl)
  obtain ⟨m,u,hu,hsum,hsize,hz,hk⟩ := ht (fun i => ‖p (i+1)-p i‖) n Fin.val J 1
    (fun _ => norm_nonneg _) (fun i => Nat.le_of_lt_succ i.isLt) (fun _ => zero_le_one) hJ
  refine ⟨m,u,hu,hsum,hsize,hz,hk.trans_eq (congrArg (C * ·) ?_)⟩
  exact (cost_path p (Velocity.current F p l b a) n).trans (fare_current F p b a hℓ n)

end UniqueCFT.Rigidity.Velocity.Circuit
end

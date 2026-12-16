module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitCompress
import Mathlib.Tactic.Ring

/-! Test a linear score on an arbitrary balanced family of leaves.
The threshold on the sample size and the cost multiplier are
independent of the tree depth, the ordering and the edge lengths. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Grove

open Circuit Finset

theorem sparse (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ N : ℕ, ∃ C ≥ (1:ℝ), ∀ {ι : Type} [Fintype ι] (d : ℕ → ℝ) (n : ℕ)
      (z : ι → ℕ) (v : ι → E) (w a : ι → ℝ),
      (∀ k, 0 ≤ d k) → (∀ i, z i ≤ n) → (∀ i, 0 ≤ w i) → net v w = 0 →
      ∀ L ≥ (0:ℝ), (∀ u : ι → ℝ, (∀ i, 0 ≤ u i) → size u ≤ N → net v u = 0 →
        (∑ i, u i * a i) ≤ L * cost d n z v u) →
      (∑ i, w i * a i) ≤ (C*L) * cost d n z v w := by
  obtain ⟨N,C,_,h⟩ := Circuit.compress E
  refine ⟨N,max 1 C,le_max_left _ _,?_⟩
  intro ι _ d n z v w a hd hz hw hn L hL hh
  obtain ⟨m,u,hu,hs,hm,he,hc⟩ := h d n z v w hd hz hw hn
  have hb := sum_le_sum (s := univ) fun j _ => hh (u j) (hu j) (hm j) (he j)
  rw [sum_comm,← mul_sum] at hb
  simp only [← sum_mul,hs] at hb
  refine hb.trans ((mul_le_mul_of_nonneg_left hc hL).trans ?_)
  rw [← mul_assoc,mul_comm L]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hL) (cost_nonneg hd n z v w)

end UniqueCFT.Rigidity.Velocity.Grove
end

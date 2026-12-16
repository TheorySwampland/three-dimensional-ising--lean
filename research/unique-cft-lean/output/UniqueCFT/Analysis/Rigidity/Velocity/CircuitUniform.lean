module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitRowCost
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSparse

/-! The same sparse decomposition can be chosen to control every
cut at once. This is stronger than control at one choice of edge
lengths and in particular prevents cancellation at a zero-flow cut. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset Set
open scoped Classical

variable {E : Type*} {ι : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {v : ι → E} {w : ι → ℝ} {n : ℕ} {z : ι → ℕ} {C : ℝ}

private theorem price_choice (h : ∀ d : ℕ → ℝ, (∀ k, 0 ≤ d k) →
    ∃ (m : ℕ) (u : Fin m → ι → ℝ), (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = w i) ∧
      (∀ j, size (u j) ≤ N) ∧ (∀ j, net v (u j) = 0) ∧
      (∑ j, cost d n z v (u j)) ≤ C * cost d n z v w)
    (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∃ f ∈ rows N v w, ∑ i, a i * rowCost n z v w C f i ≤ 0 := by
  let d := fun k : ℕ => if h : k < n then a ⟨k,h⟩ else 0
  have hd (k : ℕ) : 0 ≤ d k := by
    unfold d
    split
    · exact ha _
    exact le_rfl
  have he (i : Fin n) : d i = a i := by simp only [d,dite_eq_left i.isLt]
  obtain ⟨m,u,hu,hs,hn,hJ,hb⟩ := h d hd
  refine ⟨collect u,collect_mem hu hs hn hJ,?_⟩
  have hf := (collect_cost hd n z v u).trans hb
  simp only [cost,←Fin.sum_univ_eq_sum_range,he] at hf
  rw [sum_comm] at hf
  simp only [rowCost,mul_sub,sum_sub_distrib,sub_nonpos]
  simpa only [mul_sum,mul_left_comm C] using hf

theorem uniform_of_prices (h : ∀ d : ℕ → ℝ, (∀ k, 0 ≤ d k) →
    ∃ (m : ℕ) (u : Fin m → ι → ℝ), (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = w i) ∧
      (∀ j, size (u j) ≤ N) ∧ (∀ j, net v (u j) = 0) ∧
      (∑ j, cost d n z v (u j)) ≤ C * cost d n z v w) :
    ∃ (m : ℕ) (u : Fin m → ι → ℝ), (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = w i) ∧
      (∀ j, size (u j) ≤ N) ∧ (∀ j, net v (u j) = 0) ∧
      ∀ k < n, (∑ j, ‖flow z v (u j) k‖) ≤ C * ‖flow z v w k‖ := by
  obtain ⟨f,hf,hg⟩ := simultaneous_choice (rows_compact N v w) (rows_convex N v w)
    (rowCost_continuous n z v w C)
    (fun x _ y _ _ _ => rowCost_convex n z v w C x y) (price_choice h)
  let e := (Fintype.equivFin (Finset ι)).symm
  refine ⟨_,f ∘ e,fun j => hf.1 (e j),?_,fun j => rows_size hf (e j),
    fun j => hf.2.2.2 (e j),?_⟩
  · intro i
    exact (e.sum_comp (fun s => f s i)).trans (hf.2.1 i)
  intro k hk
  exact (e.sum_comp (fun s => ‖flow z v (f s) k‖)).trans_le (sub_nonpos.mp (hg ⟨k,hk⟩))

theorem Sparse.uniform (hs : Sparse E) :
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ {ι : Type} [Fintype ι]
      (n : ℕ) (z : ι → ℕ) (v : ι → E) (w : ι → ℝ),
      (∀ i, z i ≤ n) → (∀ i, 0 ≤ w i) → net v w = 0 →
      ∃ (m : ℕ) (u : Fin m → ι → ℝ),
        (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = w i) ∧ (∀ j, size (u j) ≤ N) ∧
        (∀ j, net v (u j) = 0) ∧ ∀ k < n, (∑ j, ‖flow z v (u j) k‖) ≤ C * ‖flow z v w k‖ := by
  obtain ⟨N,C,hC,h⟩ := hs
  refine ⟨N,C,hC,?_⟩
  intro ι _ n z v w hz hw hn
  exact uniform_of_prices (fun d hd => h d n z v w hd hz hw hn)

end UniqueCFT.Rigidity.Velocity.Circuit
end

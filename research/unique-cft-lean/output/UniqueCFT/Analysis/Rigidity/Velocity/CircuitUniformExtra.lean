module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitUniform
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitCombine
import Mathlib.Tactic.Positivity

/-! Equalize arbitrary additional vector statistics after compressing
the original charges. The pointwise control on the original cuts is
unchanged, including cuts where the auxiliary flow may be nonzero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {E Y ι κ τ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ι] [Fintype κ] [Fintype τ]

theorem combine_flow (z : ι → ℕ) (v : ι → E) (u : κ → ι → ℝ)
    (r : κ → ℝ) (k : ℕ) :
    flow z v (combine u r) k = ∑ i, r i • flow z v (u i) k := by
  simp only [combine,flow_sum,flow_smul]

theorem combine_flow_total (z : ι → ℕ) (v : ι → E) (u : κ → ι → ℝ)
    {r : τ → κ → ℝ} (hr : ∀ j i, 0 ≤ r j i) (hs : ∀ i, ∑ j, r j i = 1) (k : ℕ) :
    (∑ j, ‖flow z v (combine u (r j)) k‖) ≤ ∑ i, ‖flow z v (u i) k‖ := by
  simp only [combine_flow]
  refine (sum_le_sum (s := univ) fun j _ => norm_sum_le _ _).trans_eq ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [norm_smul_of_nonneg (hr _ i),←sum_mul,hs,one_mul]

theorem Sparse.uniform_extra (h : Sparse E) (hY : Sparse Y) :
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ {ι : Type} [Fintype ι]
      (n : ℕ) (z : ι → ℕ) (v : ι → E) (w : ι → ℝ) (g : ι → Y),
      (∀ i, z i ≤ n) → (∀ i, 0 ≤ w i) → net v w = 0 → net g w = 0 →
      ∃ (m : ℕ) (u : Fin m → ι → ℝ),
        (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = w i) ∧ (∀ j, size (u j) ≤ N) ∧
        (∀ j, net v (u j) = 0) ∧ (∀ j, net g (u j) = 0) ∧
        ∀ k < n, (∑ j, ‖flow z v (u j) k‖) ≤ C * ‖flow z v w k‖ := by
  obtain ⟨N,C,hC,h₁⟩ := h.uniform
  obtain ⟨M,_,_,h₂⟩ := hY
  refine ⟨M*N,C,hC,?_⟩
  intro ι _ n z v w g hz hw hv hg
  obtain ⟨m,u,hu,hs,hn,hJ,hf⟩ := h₁ n z v w hz hw hv
  have he := (net_split g hs).trans hg
  obtain ⟨a,r,hr,h₃,hm,h₄,_⟩ := h₂ 0 0 (fun _ => 0) _ 1
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => zero_le_one) he
  refine ⟨a,fun j => combine u (r j),fun j => combine_nonneg hu (hr j),
    combine_split hs h₃,fun j => (size_combine hn (r j)).trans (Nat.mul_le_mul_right _ (hm j)),
    ?_,?_,fun k hk => (combine_flow_total z v u hr h₃ k).trans (hf k hk)⟩
  · intro j
    rw [net_combine,net]
    simp only [hJ,smul_zero,sum_const_zero]
  intro j
  rw [net_combine]
  exact h₄ j

end UniqueCFT.Rigidity.Velocity.Circuit
end

module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitNormalize

/-! A common geometric criterion for the packet decompositions.
The error constant must be chosen before the angular tolerance and
the speed bound. The leading rate can vary from packet to packet. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def Affordable (p : ℕ → E) (J : Fin (n+1) → E) (w : Fin (n+1) → ℝ) (K : ℝ) : Prop :=
  let G := gaps (sites Fin.val w)
  let d := fun q => ‖chord p q‖
  let A := fun q : ℕ × ℕ => ⟪flow Fin.val J w q.1,chord p q⟫
  ∀ (C ε : ℝ), 1 ≤ C → 0 ≤ ε → ∀ r : ℕ × ℕ → ℝ,
    (∀ q ∈ G, r q ∈ Icc (1:ℝ) C) →
    (∀ i ∈ G, ∀ j ∈ G, comparable ε 1 (d i) (d j) (r i) (r j)) →
    ∃ m ∈ Icc (1:ℝ) C, m * (∑ q ∈ G, A q) ≤ (∑ q ∈ G, r q * A q) +
      K*ε*cost (fun i => ‖p (i+1)-p i‖) n Fin.val J w

def Criterion (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  ∃ N : ℕ, ∃ B ≥ (0:ℝ), ∃ K ≥ (0:ℝ), ∀ (F : E → ℝ) (p : ℕ → E) (l b a : ℕ → ℝ)
    (n : ℕ), l n = 0 → (∀ i, 0 ≤ l i) →
    let J := fun i : Fin (n+1) => Velocity.current F p l b a i
    ∃ (m : ℕ) (u : Fin m → Fin (n+1) → ℝ),
      (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = 1) ∧ (∀ j, size (u j) ≤ N) ∧
      (∀ j, net J (u j) = 0) ∧
      (∑ j, cost (fun i => ‖p (i+1)-p i‖) n Fin.val J (u j)) ≤
        B * ∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2 ∧
      ∀ j, Affordable p J (u j) K

theorem Prefix.affordable {p : ℕ → E} {J : Fin (n+1) → E} {w : Fin (n+1) → ℝ}
    (h : Prefix p Fin.val J w) (hn : net J w = 0) : Affordable p J w 1 := by
  unfold Affordable
  intro G d A C ε hc hε r hb hr
  have hz (q : ℕ × ℕ) (_ : q ∈ G) (he : ¬ 0 < d q) : A q = 0 := by
    unfold A
    rw [norm_le_zero_iff.mp (not_lt.mp he),inner_zero_right]
  obtain ⟨m,hm,hs⟩ := prefix_rates (S := G) (A := A) (d := d) (r := r)
    hc hε h hz hb (fun i hi j hj hp hd => (hr i hi j hj hp hd).1)
  refine ⟨m,hm,hs.trans (add_le_add le_rfl ?_)⟩
  rw [one_mul]
  apply mul_le_mul_of_nonneg_left _ hε
  refine le_trans (Finset.sum_le_sum fun q _ => ?_) (gap_cost hn p)
  rw [mul_comm]
  exact abs_real_inner_le_norm _ _

theorem PrefixCurrent.criterion [FiniteDimensional ℝ E] (h : PrefixCurrent E) : Criterion E := by
  obtain ⟨N,B,hB,h⟩ := h
  refine ⟨N,B,hB,1,zero_le_one,?_⟩
  intro F p l b a n hl hℓ J
  obtain ⟨m,u,hu,hs,hc,hn,hk,hp⟩ := h F p l b a n hl hℓ
  exact ⟨m,u,hu,hs,hc,hn,hk,fun j => (hp j).affordable (hn j)⟩

end UniqueCFT.Rigidity.Velocity.Circuit
end

module

public import UniqueCFT.Analysis.Rigidity.Velocity.Force
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Some unit direction carries at least the average projected
second moment. This applies to the combined edge and radial terms
and does not require a nontriviality assumption on the space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Finset
open scoped RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem direction_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (m : ℕ) (q : ℕ → E) (w : ℕ → ℝ) :
    (∑ j, ∑ i ∈ range m, w i * ⟪q i,b j⟫^2) = ∑ i ∈ range m, w i * ‖q i‖^2 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum,b.sum_sq_inner_left]

variable [FiniteDimensional ℝ E]

theorem exists_direction (n : ℕ) (p : ℕ → E) (l a : ℕ → ℝ)
    (ht : 0 < (∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2) +
      (∑ i ∈ range (n+1), a i * ‖p i‖^2)) :
    ∃ e : E, ‖e‖ = 1 ∧
      ((∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2) +
        (∑ i ∈ range (n+1), a i * ‖p i‖^2)) / (Module.finrank ℝ E : ℝ) ≤
      (∑ i ∈ range n, l i * ⟪p (i+1)-p i,e⟫^2) +
        (∑ i ∈ range (n+1), a i * ⟪p i,e⟫^2) := by
  let b := stdOrthonormalBasis ℝ E
  let u := fun j =>
    (∑ i ∈ range n, l i * ⟪p (i+1)-p i,b j⟫^2) +
      (∑ i ∈ range (n+1), a i * ⟪p i,b j⟫^2)
  have hu : (∑ j, u j) = (∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2) +
      (∑ i ∈ range (n+1), a i * ‖p i‖^2) := by
    unfold u
    rw [sum_add_distrib,direction_sum b n (fun i => p (i+1)-p i),direction_sum]
  have hne : (univ : Finset (Fin (Module.finrank ℝ E))).Nonempty := by
    by_contra h
    rw [← hu,Finset.not_nonempty_iff_eq_empty.mp h,sum_empty] at ht
    exact ht.false
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image _ u hne
  have hd := card_pos.mpr hne
  rw [card_univ,Fintype.card_fin] at hd
  refine ⟨b k,b.orthonormal.1 k,?_⟩
  rw [← hu,div_le_iff₀' (Nat.cast_pos.mpr hd)]
  simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_card_nsmul _ u (u k) hk

end UniqueCFT.Rigidity.Velocity
end

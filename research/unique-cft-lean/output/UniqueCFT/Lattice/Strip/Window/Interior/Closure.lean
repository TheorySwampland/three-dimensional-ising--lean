module

public import UniqueCFT.Entropy.WordVector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Commutation survives approximation on any finite list of vectors.
No uniform operator bound is used in this passage. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior

open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L R : StarSubalgebra ℝ (E →L[ℝ] E)} {a b : E →L[ℝ] E}

def Nearby (L : StarSubalgebra ℝ (E →L[ℝ] E)) (a : E →L[ℝ] E) : Prop :=
  ∀ v : Finset E, ∀ ε : ℝ, 0 < ε → ∃ x ∈ L, ∀ z ∈ v,
    dist (a z) (x z) < ε ∧ dist (adjoint a z) (adjoint x z) < ε

theorem Nearby.adj (ha : Nearby L a) : Nearby L (adjoint a) := by
  intro v ε hε
  obtain ⟨x,hx,h⟩ := ha v ε hε
  refine ⟨adjoint x,star_mem hx,fun z hz => ⟨(h z hz).2,?_⟩⟩
  rw [adjoint_adjoint, adjoint_adjoint]
  exact (h z hz).1

theorem Nearby.commutes_left (ha : Nearby L a) (h : ∀ x ∈ L, Commute x b) :
    Commute a b := by
  classical
  apply ContinuousLinearMap.ext
  intro v
  change a (b v) = b (a v)
  apply eq_of_dist_eq_zero
  apply le_antisymm _ dist_nonneg
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / (1 + ‖b‖)
  have hp : 0 < δ := by unfold δ; positivity
  obtain ⟨x,hx,hv⟩ := ha {v, b v} δ hp
  have hb := (hv (b v) (by simp)).1
  have hw := (hv v (by simp)).1
  have he : x (b v) = b (x v) := DFunLike.congr_fun (h x hx).eq v
  have hd : dist (b (x v)) (b (a v)) ≤ ‖b‖ * δ := by
    rw [dist_eq_norm, ← map_sub]
    apply (b.le_opNorm _).trans
    rw [← dist_eq_norm, dist_comm]
    exact mul_le_mul_of_nonneg_left hw.le (norm_nonneg _)
  refine (dist_triangle _ (x (b v)) _).trans ?_
  rw [he] at hb ⊢
  have heq : (1 + ‖b‖) * δ = ε := mul_div_cancel₀ _ (by positivity)
  linarith only [hb,hd,heq]

theorem Nearby.commutes (ha : Nearby L a) (hb : Nearby R b)
    (h : ∀ x ∈ L, ∀ y ∈ R, Commute x y) : Commute a b :=
  ha.commutes_left fun x hx => (hb.commutes_left fun y hy => (h x hx y hy).symm).symm

end UniqueCFT.StripWindow.Interior
end

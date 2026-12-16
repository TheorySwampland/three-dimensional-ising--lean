module

public import UniqueCFT.Analysis.Rigidity.Velocity.GroveInitial
import Mathlib.Tactic.Linarith

/-! Retain the radial estimate already present in the trajectory
selection as additional terminal half-spaces. This fixes the origin
at the limiting stage even when the original tests vanish there. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Grove

open LogBound Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : E → Set (E × ℝ)} {S : Set E} {C D t : ℝ} {x u : E}

def located (H : E → Set (E × ℝ)) (C : ℝ) (x : E) : Set (E × ℝ) :=
  H x ∪ Set.range (fun e : E => (e,C*‖x‖*‖e‖ - ⟪e,frequency x • x⟫))

theorem Motion.located (h : Motion S H C D) : Motion S (located H C) C D := by
  intro ι _ p A z hp ht ha
  obtain ⟨V,hV,hf,hv⟩ := h p A z hp ht ha
  refine ⟨V,fun i y hy => ?_,hf,hv⟩
  rcases hy with h₀|⟨e,rfl⟩
  · exact hV i y h₀
  have hu := (abs_real_inner_le_norm e _).trans
    (mul_le_mul_of_nonneg_left (hf i) (norm_nonneg e))
  rw [inner_sub_right] at hu
  dsimp only
  linarith only [(abs_le.mp hu).1]

theorem located_iff (hc : 0 ≤ C) (ht : 0 ≤ t) :
    (∀ h ∈ located H C x, 0 ≤ ⟪h.1,u⟫+h.2+t*‖h.1‖) ↔
    (∀ h ∈ H x, 0 ≤ ⟪h.1,u⟫+h.2+t*‖h.1‖) ∧ ‖u-frequency x • x‖ ≤ C*‖x‖+t := by
  rw [located,forall_mem_union,forall_mem_range]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    let v := frequency x • x-u
    by_cases hv : v = 0
    · rw [norm_sub_rev,show frequency x • x - u = 0 from hv,norm_zero]
      exact add_nonneg (mul_nonneg hc (norm_nonneg _)) ht
    have hh := h v
    have he : ‖v‖^2 = ⟪v,frequency x • x⟫-⟪v,u⟫ := by
      rw [← real_inner_self_eq_norm_sq,← inner_sub_right]
    rw [norm_sub_rev]
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hv)
    linarith only [he,hh]
  intro h e
  have hh := (abs_real_inner_le_norm e _).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg e))
  rw [inner_sub_right] at hh
  linarith only [(abs_le.mp hh).1]

end UniqueCFT.Rigidity.Velocity.Grove
end

module

public import UniqueCFT.Analysis.Rigidity.Velocity.SharedProjection
public import UniqueCFT.Analysis.Rigidity.Velocity.NormalBound
public import UniqueCFT.Analysis.Rigidity.Chain.Speed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! If the gradients admit a common inward direction, one translation
repairs every differential constraint. Only the ratio of the error to
the distance from the origin enters the remaining speed bounds. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {C k a δ : ℝ} {S : Set E} {u v w x y : E}

theorem shift_body (hv : v ∈ body F C y) (he : ‖v-u‖ ≤ a)
    (ha : 0 ≤ a) (hd : 0 < δ) (hi : Slope.Inward F S δ w) (hy : y ∈ S)
    (hr : a+a/δ ≤ ‖y‖/2) :
    ‖u+(a/δ) • w‖ ≤ (C+1)*‖y‖ ∧
    ‖y‖^2/2 ≤ ⟪y,u+(a/δ) • w⟫ ∧ 0 ≤ fderiv ℝ F y (u+(a/δ) • w) := by
  have hp := div_nonneg ha hd.le
  have hw : ‖(a/δ) • w‖ ≤ a/δ := by
    rw [norm_smul_of_nonneg hp]
    exact mul_le_of_le_one_right hp hi.1
  have hh := (abs_real_inner_le_norm y _).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  obtain ⟨h₁,h₂,h₃⟩ := body_error hv he
  have hs := mul_le_mul_of_nonneg_left (hi.2 y hy) hp
  rw [← mul_assoc,div_mul_cancel₀ _ hd.ne',mul_comm a] at hs
  refine ⟨(norm_add_le _ _).trans ?_,?_,?_⟩
  · linarith only [h₁,hw,hr,norm_nonneg y]
  · rw [inner_add_right]
    linarith only [h₂,(abs_le.mp hh).1,mul_le_mul_of_nonneg_left hr (norm_nonneg y)]
  rw [map_add,map_smul,smul_eq_mul]
  exact h₃.trans (add_le_add le_rfl hs)

theorem shared_speed (h : (shared F C k a S x).Nonempty)
    (hk : 1 ≤ k) (ha : 0 ≤ a) (hd : 0 < δ) (hi : Slope.Inward F S δ w)
    (hr : ∀ y ∈ S, a+a/δ ≤ ‖y‖/2) : Chain.Speed S F (C+1) := by
  obtain ⟨b,_,hb⟩ := h
  intro n p hp
  refine ⟨fun i => -(k • p i+b+(a/δ) • w),?_,?_⟩
  · intro i h
    obtain ⟨v,hv,he⟩ := hb _ (hp i h)
    obtain ⟨h₁,h₂,h₃⟩ := shift_body hv he ha hd hi (hp i h) (hr _ (hp i h))
    rw [norm_neg,inner_neg_right,map_neg]
    exact ⟨h₁,by linarith only [h₂],neg_nonpos.mpr h₃⟩
  intro i _
  rw [show -(k • p (i+1)+b+(a/δ) • w) - -(k • p i+b+(a/δ) • w) =
    -(k • (p (i+1)-p i)) by module,inner_neg_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  linarith only [le_mul_of_one_le_left (sq_nonneg ‖p (i+1)-p i‖) hk,sq_nonneg ‖p (i+1)-p i‖]

theorem sharedBody.shifted [FiniteDimensional ℝ E] (h : (shared F C k a S x).Nonempty)
    (ha : 0 ≤ a) (hd : 0 < δ) (hi : Slope.Inward F S δ w)
    (hr : ∀ y ∈ S, a+a/δ ≤ ‖y‖/2) (hy : y ∈ S) (u : E) :
    let z := (sharedBody h).adjust k y u + (a/δ) • w
    ‖z‖ ≤ (C+1)*‖y‖ ∧ ‖y‖^2/2 ≤ ⟪y,z⟫ ∧ 0 ≤ fderiv ℝ F y z := by
  obtain ⟨_,hv,he⟩ := sharedBody.sample h hy u
  exact shift_body hv he ha hd hi hy (hr _ hy)

end UniqueCFT.Rigidity.Velocity
end

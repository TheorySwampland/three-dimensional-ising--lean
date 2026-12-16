module

public import UniqueCFT.Analysis.Rigidity.Velocity.Project
public import UniqueCFT.Analysis.Rigidity.Chain.Speed
public import UniqueCFT.Analysis.Rigidity.Chain.Relax
import Mathlib.Tactic.Linarith

/-! A monotone increment estimate provides the simultaneous inward
velocities on every polygon, with one speed bound for all lengths. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Increment

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {V : E → E} {S : Set E} {L m : ℝ}

theorem speed (h₀ : 0 ∈ S) (hL : 0 ≤ L) (hm : 1 / 2 ≤ m) (hz : V 0 = 0)
    (hi : ∀ x ∈ S, ∀ y ∈ S, Increment L m x y (V x) (V y))
    (hf : ∀ x ∈ S, 0 ≤ fderiv ℝ F x (V x)) :
    Chain.Speed S F (2*L) := by
  have hpair (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      ⟪y-x,-V y - -V x⟫ ≤ -‖y-x‖^2/2 := by
    rw [neg_sub_neg,← neg_sub (V y) (V x),inner_neg_right]
    linarith only [(hi x hx y hy).inner,mul_le_mul_of_nonneg_right hm (sq_nonneg ‖y-x‖)]
  intro n p hp
  refine ⟨fun i => -V (p i),fun i h => ?_,fun i h =>
    hpair _ (hp i h.le) _ (hp _ h)⟩
  have ht := hpair 0 h₀ _ (hp i h)
  have hn := (hi 0 h₀ _ (hp i h)).norm hL
  rw [hz,neg_zero,sub_zero,sub_zero] at ht
  rw [hz,sub_zero,sub_zero] at hn
  refine ⟨?_,ht,?_⟩
  · rw [norm_neg]
    exact hn.trans (mul_le_mul_of_nonneg_right
      (sub_le_self _ (by linarith only [hm])) (norm_nonneg _))
  rw [map_neg]
  exact neg_nonpos.mpr (hf _ (hp i h))

theorem to_mild {C : ℝ} (h : Chain.Speed S F C) : Chain.MildSpeed S F C := by
  intro n p hp
  obtain ⟨v,hv,he⟩ := h n p hp
  refine ⟨v,hv,fun i hi => (he i hi).trans ?_⟩
  linarith only [sq_nonneg ‖p (i+1)-p i‖]

theorem mild (h₀ : 0 ∈ S) (hL : 0 ≤ L) (hm : 1 / 2 ≤ m) (hz : V 0 = 0)
    (hi : ∀ x ∈ S, ∀ y ∈ S, Increment L m x y (V x) (V y))
    (hf : ∀ x ∈ S, 0 ≤ fderiv ℝ F x (V x)) :
    Chain.MildSpeed S F (2*L) :=
  to_mild (speed h₀ hL hm hz hi hf)

end UniqueCFT.Rigidity.Velocity.Increment
end

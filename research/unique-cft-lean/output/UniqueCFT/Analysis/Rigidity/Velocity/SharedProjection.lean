module

public import UniqueCFT.Analysis.Rigidity.Velocity.Shared
public import UniqueCFT.Analysis.Rigidity.Velocity.Project
import Mathlib.Tactic.Linarith

/-! A common convex projection restores every sampled inequality
up to the prescribed pointwise tolerance. Its exact velocity at
the anchor and the one-sided slope bound are retained. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Metric Filter
open scoped RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {C k a ε L m : ℝ} {S : Set E} {x y : E}

theorem body_error {u v : E} (h : v ∈ body F C y) (he : ‖v-u‖ ≤ a) :
    ‖u‖ ≤ C*‖y‖ + a ∧ ‖y‖^2 ≤ ⟪y,u⟫ + ‖y‖*a ∧
      0 ≤ fderiv ℝ F y u + ‖fderiv ℝ F y‖*a := by
  have h₁ := (norm_sub_norm_le u v).trans ((norm_sub_rev _ _).trans_le he)
  have h₂ := (real_inner_le_norm y (v-u)).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  have h₃ := ((fderiv ℝ F y).le_opNorm _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  rw [inner_sub_right] at h₂
  rw [map_sub,Real.norm_eq_abs] at h₃
  exact ⟨by linarith only [h.1,h₁],by linarith only [h.2.1,h₂],
    by linarith only [h.2.2,(abs_le.mp h₃).2]⟩

variable [FiniteDimensional ℝ E]

def sharedBody (h : (shared F C k a S x).Nonempty) : Body E :=
  ⟨_,h,(shared_compact _ _ _ _ _ _).isComplete,shared_convex _ _ _ _ _ _⟩

namespace sharedBody

variable (h : (shared F C k a S x).Nonempty)

theorem anchor (u : E) : (sharedBody h).adjust k x u ∈ body F C x :=
  ((sharedBody h).mem (u-k • x)).1

theorem sample (hy : y ∈ S) (u : E) :
    ∃ v ∈ body F C y, ‖v-(sharedBody h).adjust k y u‖ ≤ a :=
  ((sharedBody h).mem (u-k • y)).2 y hy

theorem error (hy : y ∈ S) (u : E) :
    let w := (sharedBody h).adjust k y u
    ‖w‖ ≤ C*‖y‖+a ∧ ‖y‖^2 ≤ ⟪y,w⟫+‖y‖*a ∧
      0 ≤ fderiv ℝ F y w + ‖fderiv ℝ F y‖ * a := by
  obtain ⟨_,hv,he⟩ := sample h hy u
  exact body_error hv he

theorem tested (hy : y ∈ S) (u : E) (φ : E →L[ℝ] ℝ) {d : ℝ}
    (ht : ∀ v ∈ body F C y, d ≤ φ v) :
    d ≤ φ ((sharedBody h).adjust k y u) + ‖φ‖ * a := by
  obtain ⟨v,hv,he⟩ := sample h hy u
  have hp := (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  rw [map_sub,Real.norm_eq_abs] at hp
  exact (ht v hv).trans (sub_le_iff_le_add'.mp (abs_le.mp hp).2)

include h in
theorem adjusted {U : E → E} (hU : ∀ y ∈ S, ∀ z ∈ S, Increment L m y z (U y) (U z))
    (hl : L ≤ k) :
    ∃ V : E → E, (∀ y ∈ S, ∀ z ∈ S, Increment k m y z (V y) (V z)) ∧
      V x ∈ body F C x ∧ ∀ y ∈ S, ∃ v ∈ body F C y, ‖v-V y‖ ≤ a :=
  ⟨fun y => (sharedBody h).adjust k y (U y),
    fun _ hy _ hz => (sharedBody h).adjust_increment (hU _ hy _ hz) hl,
    anchor h _,fun _ hy => sample h hy _⟩

end sharedBody
end UniqueCFT.Rigidity.Velocity
end

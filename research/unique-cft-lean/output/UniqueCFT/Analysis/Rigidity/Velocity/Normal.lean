module

public import UniqueCFT.Analysis.Rigidity.Velocity.Refine
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A change of scalar rate restricted to a smaller normal space.
Leave all free tangent directions unchanged, retaining the same
coercivity and norm bounds. No loss depends on the number of updates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Slope (C k : ℝ) (M : Submodule ℝ E) (A : E →L[ℝ] E) : Prop where
  rate : k ∈ Icc (1:ℝ) C
  lower : ∀ x, ‖x‖^2 ≤ ⟪x,A x⟫
  upper : ∀ x, ‖A x‖ ≤ C * ‖x‖
  symm : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫
  active : ∀ x ∈ M, A x = k • x

namespace Slope

variable {C k l : ℝ} {M N : Submodule ℝ E} {A : E →L[ℝ] E}

theorem scalar (hk : k ∈ Icc (1:ℝ) C) (M : Submodule ℝ E) :
    Slope C k M (k • ContinuousLinearMap.id ℝ E) := by
  refine ⟨hk,fun x => ?_,fun x => ?_,fun x y => ?_,fun _ _ => rfl⟩
  · change ‖x‖^2 ≤ ⟪x,k • x⟫
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    exact le_mul_of_one_le_left (sq_nonneg _) hk.1
  · change ‖k • x‖ ≤ _
    rw [norm_smul_of_nonneg (zero_le_one.trans hk.1)]
    exact mul_le_mul_of_nonneg_right hk.2 (norm_nonneg _)
  change ⟪k • x,y⟫ = ⟪x,k • y⟫
  rw [real_inner_smul_left,real_inner_smul_right]

theorem linear_link (h : Slope C k M A) (x y b : E) :
    link C x y (b + A x) (b + A y) := by
  rw [link,add_sub_add_left_eq_sub,← map_sub]
  exact ⟨h.lower _,h.upper _⟩

private theorem pythagoras (x y : E) (h : ⟪x,y⟫ = 0) :
    ‖x+y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  simp only [sq]
  exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x y h

private theorem block (h : Slope C k M A) (hl : l ∈ Icc (1:ℝ) C)
    (u v : E) (hv : v ∈ M) (ho : ⟪u,v⟫ = 0) :
    ‖u+v‖^2 ≤ ⟪u+v,A u+l • v⟫ ∧ ‖A u+l • v‖ ≤ C * ‖u+v‖ := by
  have ha : ⟪A u,v⟫ = 0 := by rw [h.symm,h.active v hv,real_inner_smul_right,ho,mul_zero]
  have hp := zero_le_one.trans hl.1
  have hc := hp.trans hl.2
  constructor
  · rw [pythagoras _ _ ho,inner_add_left,inner_add_right,inner_add_right,
      real_inner_smul_right,real_inner_smul_right,ho,show ⟪v,A u⟫ = 0 by rw [real_inner_comm,ha],
      real_inner_self_eq_norm_sq,mul_zero,add_zero,zero_add]
    exact add_le_add (h.lower _) (le_mul_of_one_le_left (sq_nonneg _) hl.1)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  rw [pythagoras _ _ (show ⟪A u,l • v⟫ = 0 by rw [real_inner_smul_right,ha,mul_zero]),
    norm_smul_of_nonneg hp,mul_pow C,pythagoras _ _ ho,mul_add,← mul_pow,← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (h.upper _) 2)
    (pow_le_pow_left₀ (mul_nonneg hp (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hl.2 (norm_nonneg _)) 2)

variable [FiniteDimensional ℝ E]

def update (A : E →L[ℝ] E) (N : Submodule ℝ E) (k l : ℝ) :=
  A + (l-k) • N.starProjection

theorem update_apply (A : E →L[ℝ] E) (N : Submodule ℝ E) (k l : ℝ) (x : E) :
    update A N k l x = A x + (l-k) • N.starProjection x := rfl

theorem tangent (A : E →L[ℝ] E) (N : Submodule ℝ E) (k l : ℝ)
    (x : E) (hx : x ∈ Nᗮ) : update A N k l x = A x := by
  have he : N.starProjection x = 0 := Submodule.eq_starProjection_of_mem_orthogonal
    (N.zero_mem) (by simpa only [sub_zero] using hx)
  rw [update_apply,he,smul_zero,add_zero]

theorem updated (h : Slope C k M A) (hn : N ≤ M) (hl : l ∈ Icc (1:ℝ) C) :
    Slope C l N (update A N k l) := by
  have hb (x : E) :
      ‖x‖^2 ≤ ⟪x,update A N k l x⟫ ∧ ‖update A N k l x‖ ≤ C * ‖x‖ := by
    have hm := N.starProjection_apply_mem x
    have hv := h.block hl (x-N.starProjection x) _ (hn hm)
      (Submodule.starProjection_inner_eq_zero x _ hm)
    rw [sub_add_cancel,map_sub,h.active _ (hn hm)] at hv
    rwa [update_apply,show A x + (l-k) • N.starProjection x =
      A x - k • N.starProjection x + l • N.starProjection x by module]
  refine ⟨hl,fun x => (hb x).1,fun x => (hb x).2,?_,?_⟩
  · intro x y
    rw [update_apply,update_apply,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,h.symm,N.inner_starProjection_left_eq_right]
  intro x hx
  rw [update_apply,Submodule.starProjection_eq_self_iff.mpr hx,h.active _ (hn hx)]
  module

end Slope
end UniqueCFT.Rigidity.Velocity
end

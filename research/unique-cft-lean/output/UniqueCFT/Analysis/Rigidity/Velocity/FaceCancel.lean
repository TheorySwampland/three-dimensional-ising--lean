module

public import UniqueCFT.Analysis.Rigidity.Velocity.NormalAffine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Lift a tangential displacement to a direction of zero change of
one observable. The correction is linear in the displacement, lies
in the prescribed normal space, and vanishes for an exact normal. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Face

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {N : Submodule ℝ E} {g q x : E} {ε : ℝ} {F : E → ℝ}

def cancel (N : Submodule ℝ E) (g : E) : E →L[ℝ] E :=
  (innerSL ℝ (N.starProjection g-g)).smulRight
    ((‖N.starProjection g‖^2)⁻¹ • N.starProjection g)

theorem cancel_apply (N : Submodule ℝ E) (g q : E) :
    cancel N g q = (⟪N.starProjection g-g,q⟫ / ‖N.starProjection g‖^2) • N.starProjection g := by
  rw [div_eq_mul_inv,← smul_smul]
  rfl

theorem cancel_mem (N : Submodule ℝ E) (g q : E) : cancel N g q ∈ N := by
  rw [cancel_apply]
  exact N.smul_mem _ (N.starProjection_apply_mem _)

theorem cancel_bound (hε : 0 ≤ ε) (he : ε ≤ 1/2)
    (hg : ‖g-N.starProjection g‖ ≤ ε*‖g‖) (q : E) :
    ‖cancel N g q‖ ≤ 2*ε*‖q‖ := by
  rw [cancel_apply,norm_smul,Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg ‖N.starProjection g‖)]
  rcases (norm_nonneg (N.starProjection g)).eq_or_lt with h|h
  · rw [← h,mul_zero]
    positivity
  have hn := (norm_sub_norm_le g _).trans hg
  have ht : ‖g‖ ≤ 2*‖N.starProjection g‖ := by
    linarith only [hn,mul_le_mul_of_nonneg_right he (norm_nonneg g)]
  have hb := (abs_real_inner_le_norm (N.starProjection g-g) q).trans
    (mul_le_mul_of_nonneg_right ((norm_sub_rev _ _).trans_le
      (hg.trans (mul_le_mul_of_nonneg_left ht hε))) (norm_nonneg _))
  rw [sq,div_mul_eq_div_div,mul_comm _ ‖N.starProjection g‖,mul_div_cancel₀ _ h.ne']
  exact (div_le_iff₀ h).mpr (by linarith only [hb])

theorem cancel_inner (he : ε ≤ 1/2) (hg : ‖g-N.starProjection g‖ ≤ ε*‖g‖) (q : E) :
    ⟪g,q+cancel N g q⟫ = ⟪N.starProjection g,q⟫ := by
  have hm : ⟪g,N.starProjection g⟫ = ‖N.starProjection g‖^2 := by
    have hh := Submodule.starProjection_inner_eq_zero g _ (N.starProjection_apply_mem g)
    rw [inner_sub_left,real_inner_self_eq_norm_sq] at hh
    exact sub_eq_zero.mp hh
  rcases (norm_nonneg (N.starProjection g)).eq_or_lt with h|h
  · have hn := (norm_sub_norm_le g _).trans hg
    have hh : ‖g‖ = 0 := by
      linarith only [hn,h,mul_le_mul_of_nonneg_right he (norm_nonneg g),norm_nonneg g]
    rw [norm_eq_zero.mp hh,map_zero,inner_zero_left,inner_zero_left]
  rw [cancel_apply,inner_add_right,real_inner_smul_right,hm,
    div_mul_cancel₀ _ (pow_ne_zero _ h.ne'),inner_sub_left,add_sub_cancel]

theorem cancel_derivative (he : ε ≤ 1/2)
    (hg : ‖gradient F x-N.starProjection (gradient F x)‖ ≤ ε*‖fderiv ℝ F x‖)
    (hq : q ∈ Nᗮ) :
    fderiv ℝ F x (q+cancel N (gradient F x) q) = 0 := by
  have hh : ‖gradient F x‖ = ‖fderiv ℝ F x‖ := by
    rw [gradient,LinearIsometryEquiv.norm_map]
  rw [← hh] at hg
  rw [← inner_gradient_left,cancel_inner he hg]
  exact hq _ (N.starProjection_apply_mem _)

end UniqueCFT.Rigidity.Velocity.Face
end

module

public import UniqueCFT.Analysis.Rigidity.Velocity.Normal
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

/-! Retain the tangent part of the old affine velocity and install
the new scalar rate and offset on the normal space. This operation is
exact for gradients in that space and has a quantitative error on the
other gradients. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Slope

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {C k l : ℝ} {M N : Submodule ℝ E} {A : E →L[ℝ] E}

theorem projected (h : Slope C k M A) (hn : N ≤ M) (x : E) :
    N.starProjection (A x) = k • N.starProjection x := by
  apply ext_inner_left ℝ
  intro v
  rw [← N.inner_starProjection_left_eq_right,← h.symm,h.active _ (hn (N.starProjection_apply_mem v)),
    real_inner_smul_left,real_inner_smul_right,N.inner_starProjection_left_eq_right]

def replace (N : Submodule ℝ E) (u v : E) := u + N.starProjection (v-u)

theorem replace_distance (N : Submodule ℝ E) (u v : E) :
    ‖replace N u v-u‖ ≤ ‖v-u‖ := by
  rw [replace,add_sub_cancel_left]
  exact N.norm_starProjection_apply_le _

theorem replace_normal (N : Submodule ℝ E) (u v : E) :
    N.starProjection (replace N u v) = N.starProjection v := by
  rw [replace,map_add,Submodule.starProjection_eq_self_iff.mpr (N.starProjection_apply_mem _),
    map_sub,add_sub_cancel]

theorem replace_tangent (N : Submodule ℝ E) (u v : E) :
    Nᗮ.starProjection (replace N u v) = Nᗮ.starProjection u := by
  rw [replace,map_add,Nᗮ.starProjection_apply_eq_zero_iff.mpr
    (Submodule.le_orthogonal_orthogonal _ (N.starProjection_apply_mem _)),add_zero]

theorem replace_inner (N : Submodule ℝ E) (u v g : E) :
    ⟪g,v⟫ - ⟪g,replace N u v⟫ = ⟪g-N.starProjection g,v-u⟫ := by
  rw [replace,inner_add_right,← N.inner_starProjection_left_eq_right,inner_sub_left,
    inner_sub_right,inner_sub_right]
  abel

theorem replace_gap (N : Submodule ℝ E) (u v g : E) :
    |⟪g,v⟫ - ⟪g,replace N u v⟫| ≤ ‖g-N.starProjection g‖ * ‖v-u‖ := by
  rw [replace_inner]
  exact abs_real_inner_le_norm _ _

theorem replace_derivative (N : Submodule ℝ E) (u v : E) {F : E → ℝ} {x : E}
    (hg : gradient F x ∈ N) :
    fderiv ℝ F x (replace N u v) = fderiv ℝ F x v := by
  have he := replace_inner N u v (gradient F x)
  rw [Submodule.starProjection_eq_self_iff.mpr hg,sub_self,inner_zero_left,
    inner_gradient_left,inner_gradient_left] at he
  exact (sub_eq_zero.mp he).symm

theorem replace_affine (h : Slope C k M A) (hn : N ≤ M) (u v : E) (l : ℝ) (x : E) :
    replace N (u+A x) (v+l • x) = replace N u v + update A N k l x := by
  rw [replace,replace,update_apply,map_sub,map_add,map_add,map_smul,h.projected hn,map_sub]
  module

theorem replace_link (h : Slope C k M A) (hn : N ≤ M) (hl : l ∈ Icc (1:ℝ) C)
    (u v x y : E) :
    link C x y (replace N (u+A x) (v+l • x)) (replace N (u+A y) (v+l • y)) := by
  rw [h.replace_affine hn,h.replace_affine hn]
  exact (h.updated hn hl).linear_link x y _

end UniqueCFT.Rigidity.Velocity.Slope
end

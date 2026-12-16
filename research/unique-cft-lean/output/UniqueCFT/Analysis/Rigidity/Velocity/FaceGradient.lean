module

public import UniqueCFT.Analysis.Rigidity.Velocity.FaceSplit
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import UniqueCFT.Analysis.Rigidity.Velocity.NormalBound
import Mathlib.Tactic.Linarith

/-! Apply the uniform splitting to the normalized nonzero gradients.
The inner tests bound the normal component of every vector satisfying
the linear constraints with an additive error. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Face

open Set Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {N : Submodule ℝ E} {w u x : E} {S T : Set E}
    {δ η ε a : ℝ} {F : E → ℝ}

theorem Tests.control (h : Tests S N δ η) (ha : 0 ≤ a) (hη : 0 ≤ η)
    (hu : ∀ g ∈ S, -a ≤ ⟪g,u⟫) :
    δ*‖N.starProjection u‖ ≤ a+η*‖u‖ := by
  let v := N.starProjection u
  rcases (norm_nonneg v).eq_or_lt with he|hp
  · change δ*‖v‖ ≤ _
    rw [← he,mul_zero]
    exact add_nonneg ha (mul_nonneg hη (norm_nonneg _))
  have hv : ‖v‖⁻¹ • v ∈ sphere (0:E) 1 ∩ (N : Set E) := by
    refine ⟨?_,N.smul_mem _ (N.starProjection_apply_mem u)⟩
    rw [mem_sphere_zero_iff_norm,norm_smul_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne']
  obtain ⟨g,hg,hn,hg'⟩ := h _ hv
  rw [real_inner_smul_right,inv_mul_lt_iff₀ hp] at hg'
  have ht := (real_inner_le_norm (g-N.starProjection g) u).trans
    (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _))
  rw [inner_sub_left,N.inner_starProjection_left_eq_right] at ht
  change ⟪g,u⟫ - ⟪g,v⟫ ≤ _ at ht
  change δ*‖v‖ ≤ _
  linarith only [ht,hu _ hg,hg']

def gradients (F : E → ℝ) (S : Set E) : Set E :=
  {g | ∃ x ∈ S, 0 < ‖fderiv ℝ F x‖ ∧ gradient F x = ‖fderiv ℝ F x‖ • g}

theorem gradients_unit (F : E → ℝ) (S : Set E) :
    gradients F S ⊆ sphere (0:E) 1 := by
  rintro g ⟨x,_,hp,he⟩
  have hm := congrArg norm he
  rw [gradient,LinearIsometryEquiv.norm_map,norm_smul_of_nonneg hp.le] at hm
  rw [mem_sphere_zero_iff_norm]
  exact mul_left_cancel₀ hp.ne' (hm.symm.trans (mul_one _).symm)

theorem gradient_split (F : E → ℝ) (hε : 0 < ε) {b : ℝ → ℝ}
    (hb : ∀ d > (0:ℝ), 0 < b d) :
    ∃ κ > (0:ℝ), ∀ S : Set E, Split (gradients F S) κ ε b := by
  obtain ⟨κ,hκ,h⟩ := split E hε hb
  exact ⟨κ,hκ,fun S => h _ (gradients_unit F S)⟩

theorem Outer.gradient_cases (h : Outer (gradients F S) N w δ ε) (hx : x ∈ S) :
    ‖gradient F x-N.starProjection (gradient F x)‖ ≤ ε*‖fderiv ℝ F x‖ ∨
      δ*‖fderiv ℝ F x‖ ≤ fderiv ℝ F x w := by
  rcases (norm_nonneg (fderiv ℝ F x)).eq_or_lt with he|hp
  · right
    rw [norm_eq_zero.mp he.symm]
    simp
  let g := ‖fderiv ℝ F x‖⁻¹ • gradient F x
  have he : gradient F x = ‖fderiv ℝ F x‖ • g := (smul_inv_smul₀ hp.ne' _).symm
  rcases h g ⟨x,hx,hp,he⟩ with hn|hw
  · left
    rw [he,map_smul,← smul_sub,norm_smul_of_nonneg hp.le,mul_comm ε]
    exact mul_le_mul_of_nonneg_left hn.le hp.le
  right
  rw [← inner_gradient_left,he,real_inner_smul_left,mul_comm δ]
  exact mul_le_mul_of_nonneg_left hw.le hp.le

theorem Outer.inward (h : Outer (gradients F S) N w δ ε) (hw : ‖w‖ ≤ 1) :
    Slope.Inward F {x ∈ S |
      ε*‖fderiv ℝ F x‖ < ‖gradient F x-N.starProjection (gradient F x)‖} δ w :=
  ⟨hw,fun _ hx => (h.gradient_cases hx.1).resolve_left hx.2.not_ge⟩

theorem Tests.gradient_control (h : Tests (gradients F S) N δ η) (ha : 0 ≤ a)
    (hη : 0 ≤ η) (hu : ∀ x ∈ S, 0 ≤ fderiv ℝ F x u + ‖fderiv ℝ F x‖*a) :
    δ*‖N.starProjection u‖ ≤ a+η*‖u‖ := by
  apply h.control ha hη
  rintro g ⟨x,hx,hp,he⟩
  have hh := hu x hx
  rw [← inner_gradient_left,he,real_inner_smul_left,← mul_add] at hh
  exact neg_le_iff_add_nonneg.mpr (nonneg_of_mul_nonneg_right hh hp)

end UniqueCFT.Rigidity.Velocity.Face
end

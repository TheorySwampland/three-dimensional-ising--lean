module

public import UniqueCFT.Analysis.Rigidity.Velocity.FaceBall
public import UniqueCFT.Analysis.Rigidity.Velocity.SharedShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! A common tangential translation secures every outer inequality
even after an arbitrary bounded correction. The inner tests are
affected only by the deviation of their gradients from the normal
space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Face

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {N : Submodule ℝ E} {w u v x y : E} {S : Set E}
    {δ ε a b C k t : ℝ} {F : E → ℝ}

theorem tangent_bound (hw : w ∈ Nᗮ) (hw' : ‖w‖ ≤ 1)
    (hy : ‖gradient F y - N.starProjection (gradient F y)‖ ≤ ε*‖fderiv ℝ F y‖) :
    |fderiv ℝ F y w| ≤ ε*‖fderiv ℝ F y‖ := by
  have hp : ⟪N.starProjection (gradient F y),w⟫ = 0 :=
    hw _ (N.starProjection_apply_mem _)
  have hh := (abs_real_inner_le_norm (gradient F y - N.starProjection (gradient F y)) w).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hw').trans hy)
  rwa [inner_sub_left,hp,sub_zero,inner_gradient_left] at hh

omit [FiniteDimensional ℝ E] in
theorem outer_shift (hy : δ*‖fderiv ℝ F y‖ ≤ fderiv ℝ F y w) (ht : 0 ≤ t)
    (ha : a+b ≤ t*δ) (hu : 0 ≤ fderiv ℝ F y u + ‖fderiv ℝ F y‖*a) (hv : ‖v‖ ≤ b) :
    0 ≤ fderiv ℝ F y (u+t • w+v) := by
  have hl := ((fderiv ℝ F y).le_opNorm v).trans
    (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  rw [Real.norm_eq_abs] at hl
  rw [map_add,map_add,map_smul,smul_eq_mul]
  linarith only [(abs_le.mp hl).1,hu,mul_le_mul_of_nonneg_left hy ht,
    mul_le_mul_of_nonneg_right ha (norm_nonneg (fderiv ℝ F y))]

theorem Outer.shift (h : Outer (gradients F S) N w δ ε) (ht : 0 ≤ t)
    (ha : a+b ≤ t*δ) (hy : y ∈ S) (hu : 0 ≤ fderiv ℝ F y u + ‖fderiv ℝ F y‖*a)
    (hv : ‖v‖ ≤ b) (hin : ‖gradient F y - N.starProjection (gradient F y)‖ ≤
      ε*‖fderiv ℝ F y‖ → 0 ≤ fderiv ℝ F y (u+t • w+v)) :
    0 ≤ fderiv ℝ F y (u+t • w+v) :=
  (h.gradient_cases hy).elim hin (fun hg => outer_shift hg ht ha hu hv)

theorem Outer.speed (h : Outer (gradients F S) N w δ ε) (hw : ‖w‖ ≤ 1)
    (ht : 0 ≤ t) (ha : a+b ≤ t*δ)
    (hk : 1 ≤ k) (hs : ∃ c ∈ shared F C k a S x, ∃ V : E → E,
      (∀ y ∈ S, ‖V y‖ ≤ b) ∧
      (∀ y ∈ S, ‖gradient F y - N.starProjection (gradient F y)‖ ≤ ε*‖fderiv ℝ F y‖ →
        0 ≤ fderiv ℝ F y (k • y+c+t • w+V y)) ∧
      ∀ y ∈ S, ∀ z ∈ S, -(‖z-y‖^2/2) ≤ ⟪z-y,V z-V y⟫)
    (hr : ∀ y ∈ S, a+t+b ≤ ‖y‖/2) : Chain.Speed S F (C+1) := by
  obtain ⟨c,hc,V,hv,hi,he⟩ := hs
  intro n p hp
  let U (y : E) := k • y+c+t • w+V y
  refine ⟨fun i => -U (p i),?_,?_⟩
  · intro i hi'
    let y := p i
    have hy : y ∈ S := hp i hi'
    obtain ⟨v,hv',he'⟩ := hc.2 y hy
    obtain ⟨hn,hg,hd⟩ := body_error hv' he'
    have hm : ‖t • w + V y‖ ≤ t+b := by
      refine (norm_add_le _ _).trans (add_le_add ?_ (hv _ hy))
      rw [norm_smul_of_nonneg ht]
      exact mul_le_of_le_one_right ht hw
    have hh := (abs_real_inner_le_norm y _).trans (mul_le_mul_of_nonneg_left hm (norm_nonneg _))
    change ‖-U y‖ ≤ _ ∧ ⟪y,-U y⟫ ≤ _ ∧ fderiv ℝ F y (-U y) ≤ 0
    rw [norm_neg,inner_neg_right,map_neg]
    refine ⟨?_,?_,neg_nonpos.mpr (h.shift ht ha hy hd (hv _ hy) (hi _ hy))⟩
    · change ‖U y‖ ≤ (C+1)*‖y‖
      dsimp only [U]
      rw [add_assoc]
      refine (norm_add_le _ _).trans ?_
      linarith only [hn,hm,hr y hy,norm_nonneg y]
    change -⟪y,U y⟫ ≤ -‖y‖^2/2
    dsimp only [U]
    rw [add_assoc,inner_add_right]
    linarith only [hg,(abs_le.mp hh).1,mul_le_mul_of_nonneg_left (hr y hy) (norm_nonneg y)]
  intro i hi'
  have ha' := he _ (hp i hi'.le) _ (hp _ hi')
  rw [show -U (p (i+1)) - -U (p i) =
    -(k • (p (i+1)-p i)+(V (p (i+1))-V (p i))) by dsimp [U]; module,
    inner_neg_right,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  linarith only [ha',le_mul_of_one_le_left (sq_nonneg ‖p (i+1)-p i‖) hk]

end UniqueCFT.Rigidity.Velocity.Face
end

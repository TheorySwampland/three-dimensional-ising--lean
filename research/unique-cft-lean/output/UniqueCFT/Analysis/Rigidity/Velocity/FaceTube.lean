module

public import UniqueCFT.Analysis.Rigidity.Velocity.FaceCancel
public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectTube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! A tangent translation acts on the actual velocity body and
on its tubes. After a small normal correction the derivative is
unchanged. Without the correction only its size enters the tube
radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Face

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {N : Submodule ℝ E} {q u x : E}
    {ε C t a : ℝ} {F : E → ℝ}

theorem cancel_small (hε : 0 ≤ ε) (he : ε ≤ 1/2)
    (hg : ‖gradient F x-N.starProjection (gradient F x)‖ ≤ ε*‖fderiv ℝ F x‖) (q : E) :
    ‖cancel N (gradient F x) q‖ ≤ 2*ε*‖q‖ ∧ ‖q+cancel N (gradient F x) q‖ ≤ 2*‖q‖ := by
  have hh : ‖gradient F x‖ = ‖fderiv ℝ F x‖ := by
    rw [gradient,LinearIsometryEquiv.norm_map]
  rw [← hh] at hg
  have hc := cancel_bound hε he hg q
  refine ⟨hc,(norm_add_le _ _).trans ?_⟩
  linarith only [hc,mul_le_mul_of_nonneg_right he (norm_nonneg q)]

theorem move_body (hε : 0 ≤ ε) (he : ε ≤ 1/2)
    (hg : ‖gradient F x-N.starProjection (gradient F x)‖ ≤ ε*‖fderiv ℝ F x‖)
    (hq : q ∈ Nᗮ) (ht : 1 ≤ t) (hb : 2*‖q‖ ≤ (t-1)*‖x‖) (hu : u ∈ body F C x) :
    t • u + (q+cancel N (gradient F x) q) ∈ body F (t*C+(t-1)) x := by
  have ht' := zero_le_one.trans ht
  have hm := (cancel_small hε he hg q).2.trans hb
  refine ⟨(norm_add_le _ _).trans ?_,?_,?_⟩
  · rw [norm_smul_of_nonneg ht',add_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hu.1 ht') hm
  · rw [inner_add_right,real_inner_smul_right]
    have hi := (abs_real_inner_le_norm x _).trans (mul_le_mul_of_nonneg_left hm (norm_nonneg _))
    linarith only [(abs_le.mp hi).1,mul_le_mul_of_nonneg_left hu.2.1 ht']
  rw [map_add,cancel_derivative he hg hq,add_zero,map_smul,smul_eq_mul]
  exact mul_nonneg ht' hu.2.2

theorem move_tube (hε : 0 ≤ ε) (he : ε ≤ 1/2)
    (hg : ‖gradient F x-N.starProjection (gradient F x)‖ ≤ ε*‖fderiv ℝ F x‖)
    (hq : q ∈ Nᗮ) (ht : 1 ≤ t) (hb : 2*‖q‖ ≤ (t-1)*‖x‖)
    (hu : u ∈ tube F C a x) :
    t • u + (q+cancel N (gradient F x) q) ∈ tube F (t*C+(t-1)) (t*a) x ∧
    t • u + q ∈ tube F (t*C+(t-1)) (t*a + 2*ε*‖q‖) x := by
  obtain ⟨v,hv,hd⟩ := hu
  have hm := move_body hε he hg hq ht hb hv
  have hc := mul_le_mul_of_nonneg_left hd (zero_le_one.trans ht)
  refine ⟨⟨_,hm,?_⟩,⟨_,hm,?_⟩⟩
  · rw [add_sub_add_right_eq_sub,← smul_sub,norm_smul_of_nonneg (zero_le_one.trans ht)]
    exact hc
  rw [add_sub_add_comm,add_sub_cancel_left,← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul_of_nonneg (zero_le_one.trans ht)]
  exact add_le_add hc (cancel_small hε he hg q).1

theorem move_reserved (hε : 0 ≤ ε) (he : ε ≤ 1/2)
    (hg : ‖gradient F x-N.starProjection (gradient F x)‖ ≤ ε*‖fderiv ℝ F x‖)
    (hq : q ∈ Nᗮ) (hn : ‖u‖+2*‖q‖ ≤ C*‖x‖)
    (hr : ‖x‖^2+‖x‖*(2*‖q‖) ≤ ⟪x,u⟫) (hd : 0 ≤ fderiv ℝ F x u) :
    u+(q+cancel N (gradient F x) q) ∈ body F C x ∧
    u+q ∈ tube F C (2*ε*‖q‖) x := by
  obtain ⟨hc,hm⟩ := cancel_small hε he hg q
  have ht : u+(q+cancel N (gradient F x) q) ∈ body F C x := by
    refine ⟨(norm_add_le _ _).trans ((add_le_add le_rfl hm).trans hn),?_,?_⟩
    · rw [inner_add_right]
      have hi := (abs_real_inner_le_norm x _).trans (mul_le_mul_of_nonneg_left hm (norm_nonneg _))
      linarith only [(abs_le.mp hi).1,hr]
    rwa [map_add,cancel_derivative he hg hq,add_zero]
  refine ⟨ht,_,ht,?_⟩
  rwa [add_sub_add_left_eq_sub,add_sub_cancel_left]

end UniqueCFT.Rigidity.Velocity.Face
end

module

public import UniqueCFT.Analysis.Rigidity.Velocity.FaceWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! The transverse part of a displacement may also be controlled
directly by a one-sided bound. This includes shifts that move some
constraints strictly inwards while only grazing the others. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Face

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {N : Submodule ℝ E} {q u w x y : E}
    {ε C D t a b k l r δ : ℝ} {F : E → ℝ} {S : Set E}

def unit (F : E → ℝ) (x : E) : E :=
  ‖fderiv ℝ F x‖⁻¹ • gradient F x

theorem unit_norm (F : E → ℝ) (x : E) : ‖unit F x‖ ≤ 1 := by
  have hh : ‖gradient F x‖ = ‖fderiv ℝ F x‖ := by
    rw [gradient,LinearIsometryEquiv.norm_map]
  rw [unit,norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),hh]
  exact inv_mul_le_one

theorem unit_value (F : E → ℝ) (x : E) :
    fderiv ℝ F x (unit F x) = ‖fderiv ℝ F x‖ := by
  have hh : ‖gradient F x‖ = ‖fderiv ℝ F x‖ := by
    rw [gradient,LinearIsometryEquiv.norm_map]
  rw [unit,← inner_gradient_left,real_inner_smul_right,real_inner_self_eq_norm_sq,hh]
  rcases (norm_nonneg (fderiv ℝ F x)).eq_or_lt with he|hp
  · simp [← he]
  rw [sq,inv_mul_cancel_left₀ hp.ne']

theorem move_direction (hu : u ∈ tube F C a x) (ht : 1 ≤ t)
    (hb : 0 ≤ b) (hq : ‖q‖+b ≤ (t-1)*‖x‖)
    (hd : 0 ≤ fderiv ℝ F x q + b*‖fderiv ℝ F x‖) :
    t • u + q ∈ tube F (t*C+(t-1)) (t*a+b) x := by
  obtain ⟨v,hv,he⟩ := hu
  have ht' := zero_le_one.trans ht
  have hw : ‖b • unit F x‖ ≤ b := by
    rw [norm_smul_of_nonneg hb]
    exact mul_le_of_le_one_right hb (unit_norm _ _)
  have hm := (norm_add_le q _).trans ((add_le_add le_rfl hw).trans hq)
  refine ⟨t • v+(q+b • unit F x),⟨(norm_add_le _ _).trans ?_,?_,?_⟩,?_⟩
  · rw [norm_smul_of_nonneg ht',add_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hv.1 ht') hm
  · rw [inner_add_right,real_inner_smul_right]
    have hi := (abs_real_inner_le_norm x _).trans (mul_le_mul_of_nonneg_left hm (norm_nonneg _))
    linarith only [(abs_le.mp hi).1,mul_le_mul_of_nonneg_left hv.2.1 ht']
  · rw [map_add,map_add,map_smul,map_smul,unit_value,smul_eq_mul,smul_eq_mul]
    exact add_nonneg (mul_nonneg ht' hv.2.2) hd
  rw [add_sub_add_comm,add_sub_cancel_left,← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul_of_nonneg ht']
  exact add_le_add (mul_le_mul_of_nonneg_left he ht') hw

theorem move_rate (hu : k • (y-x)+w ∈ tube F C a y) (ht : 1 ≤ t) (hb : 0 ≤ b)
    (hq : ‖(l-t*k) • (y-x)+q‖+b ≤ (t-1)*‖y‖)
    (hd : 0 ≤ fderiv ℝ F y ((l-t*k) • (y-x)+q) + b*‖fderiv ℝ F y‖) :
    l • (y-x)+(t • w+q) ∈ tube F (t*C+(t-1)) (t*a+b) y := by
  rw [show l • (y-x)+(t • w+q) =
    t • (k • (y-x)+w)+((l-t*k) • (y-x)+q) by module]
  exact move_direction hu ht hb hq hd

theorem margin_window (hu : u ∈ Pass.window (tube F C a) S r k x) (ht : 1 ≤ t) (hb : 0 ≤ b)
    (h : ∀ y ∈ S, ‖y-x‖ < 2*r →
      ‖(l-t*k) • (y-x)+q‖+b ≤ (t-1)*‖y‖ ∧
      0 ≤ fderiv ℝ F y ((l-t*k) • (y-x)+q) + b*‖fderiv ℝ F y‖) :
    t • u+q ∈ Pass.window (tube F (t*C+(t-1)) (t*a+b)) S r l x :=
  fun hx y hy hr => move_rate (hu hx y hy hr) ht hb (h y hy hr).1 (h y hy hr).2

end UniqueCFT.Rigidity.Velocity.Face
end

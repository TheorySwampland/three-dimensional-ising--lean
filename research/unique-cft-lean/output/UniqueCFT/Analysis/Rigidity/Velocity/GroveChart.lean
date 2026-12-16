module

public import UniqueCFT.Analysis.Rigidity.Velocity.Grove
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite list of leaves, placed along a line in depth-first order.
The shifts add the prescribed affine displacements along the branch.
Any Lipschitz choice for the shifted leaves can be read back at the
root, with a single error budget at each vertex. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Grove

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Chart (S : Set E) (H : E → Set (E × ℝ)) (B : ℕ) (D δ r : ℝ) (x g : E) (a : ℝ) where
  I : Type
  finite : Fintype I
  first : I
  p : I → E
  A : I → E
  z : I → ℝ
  site : ∀ i, p i ∈ S
  loc : ∀ i, ‖p i-x‖ ≤ 10*r
  affine : ∀ i, ‖A i-(-Real.log r) • (p i-x)‖ ≤ 20*r
  time : ∀ i, z i ∈ Icc (0:ℝ) (2*B*r)
  travel : ∀ i j, ‖p i-p j‖ ≤ 20*|z i-z j|
  error : ∀ i j,
    ‖A i-A j-LogBound.frequency (p i-p j) • (p i-p j)‖ ≤ 500*|z i-z j|
  read : ∀ V : I → E, (∀ i, ∀ h ∈ H (p i), 0 ≤ ⟪h.1,V i + A i⟫ + h.2) →
    (∀ i j, ‖V i-V j‖ ≤ D*|z i-z j|) → ∀ u, ‖u-V first‖ ≤ δ*r → 0 ≤ ⟪g,u⟫+a

variable {S : Set E} {H : E → Set (E × ℝ)} {B : ℕ} {D δ r q a : ℝ} {x g : E}

theorem pay {u v g : E} {a δ r : ℝ} (h : 0 ≤ ⟪g,v⟫+a)
    (hv : ‖u-v‖ ≤ δ*r) : 0 ≤ ⟪g,u⟫+(a+δ*r*‖g‖) := by
  have hh := (abs_real_inner_le_norm g (u-v)).trans
    (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  rw [inner_sub_right] at hh
  linarith only [h,(abs_le.mp hh).1]

theorem chart_leaf (hr : 0 < r) (hx : x ∈ S) (h : test S H B q δ 0 r x g a) :
    Nonempty (Chart S H B D δ r x g a) := by
  obtain ⟨t,ht,b,hb,rfl,rfl⟩ := h
  refine ⟨⟨Unit,inferInstance,(),fun _ => x,fun _ => 0,fun _ => 0,fun _ => hx,
    fun _ => ?_,fun _ => ?_,fun _ => ?_,fun _ _ => ?_,fun _ _ => ?_,?_⟩⟩
  · rw [sub_self,norm_zero]
    positivity
  · rw [sub_self,smul_zero,sub_zero,norm_zero]
    positivity
  · exact ⟨le_rfl,by positivity⟩
  · simp
  · simp
  intro V hv _ u hu
  rw [add_comm (δ*r*‖t • b.1‖)]
  refine pay ?_ hu
  have hh := mul_nonneg ht (hv () b hb)
  rwa [add_zero,mul_add,← real_inner_smul_left] at hh

end UniqueCFT.Rigidity.Velocity.Grove
end

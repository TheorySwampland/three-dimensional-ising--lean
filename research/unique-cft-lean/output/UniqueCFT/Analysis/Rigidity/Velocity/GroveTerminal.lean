module

public import UniqueCFT.Analysis.Rigidity.Velocity.Grove
import Mathlib.Tactic.Linarith

/-! Terminal half-space for the logarithmic ascent of the observable.
Its slack is the radius allowance multiplied by the norm of the
gradient. The same formula applies at a zero of the observable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Grove

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} {F : E → ℝ} {B : ℕ} {q δ C r : ℝ} {x u : E}

def terminal (F : E → ℝ) (C : ℝ) (x : E) : Set (E × ℝ) :=
  {(gradient F x, (Real.log (F x)+C)*F x)}

theorem terminal_test (F : E → ℝ) (C : ℝ) (x u : E) :
    (∀ h ∈ terminal F C x, 0 ≤ ⟪h.1,u⟫+h.2) ↔
      (-Real.log (F x)-C)*F x ≤ fderiv ℝ F x u := by
  simp only [terminal,forall_mem_singleton,inner_gradient_left]
  constructor <;> intro h <;> linarith only [h]

theorem K_leaf (h : u ∈ K S (terminal F C) B q δ 0 r x) :
    (-Real.log (F x)-C)*F x - δ*r*‖gradient F x‖ ≤ fderiv ℝ F x u := by
  have ht : test S (terminal F C) B q δ 0 r x (gradient F x)
      (δ*r*‖gradient F x‖+(Real.log (F x)+C)*F x) := by
    rw [test]
    exact ⟨1,zero_le_one,_,mem_singleton _,(one_smul _ _).symm,
      by simp only [one_mul]⟩
  have hu := h _ _ ht
  rw [inner_gradient_left] at hu
  linarith only [hu]

theorem mem_K_leaf (h : (-Real.log (F x)-C)*F x - δ*r*‖gradient F x‖ ≤
    fderiv ℝ F x u) : u ∈ K S (terminal F C) B q δ 0 r x := by
  intro g a hh
  rw [test] at hh
  obtain ⟨t,ht,z,hz,rfl,rfl⟩ := hh
  obtain rfl := mem_singleton_iff.mp hz
  rw [real_inner_smul_left,inner_gradient_left,norm_smul_of_nonneg ht]
  linarith only [mul_le_mul_of_nonneg_left h ht]

end UniqueCFT.Rigidity.Velocity.Grove
end

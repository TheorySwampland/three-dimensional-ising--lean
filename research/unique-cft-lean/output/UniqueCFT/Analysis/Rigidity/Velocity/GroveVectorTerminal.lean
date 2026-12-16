module

public import UniqueCFT.Analysis.Rigidity.Velocity.GroveTerminal
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! The vector terminal constraint also controls the entire derivative.
Each unit test uses the negative adjoint of the derivative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Grove

open Set Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem norm_by_tests (v : E) (a : ℝ) :
    (∀ z ∈ closedBall (0:E) 1, ⟪z,v⟫ ≤ a) ↔ ‖v‖ ≤ a := by
  constructor
  · intro h
    by_cases hv : v = 0
    · simpa only [hv,norm_zero,inner_zero_left] using h 0 (mem_closedBall_self zero_le_one)
    have he : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul_of_nonneg (by positivity : 0 ≤ ‖v‖⁻¹),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have ht := h _ (mem_closedBall_zero_iff.mpr he.le)
    rwa [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,←mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv),one_mul] at ht
  intro h z hz
  exact (real_inner_le_norm _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.mp hz)).trans h)

variable [FiniteDimensional ℝ E]

def vectorTerminal (f : E → E) (C η : ℝ) (x : E) : Set (E × ℝ) :=
  terminal (fun y => ‖f y‖^2) C x ∪
    (fun z => (-(fderiv ℝ f x).adjoint z, C * ‖f x‖^(1-η))) '' closedBall (0:E) 1

theorem vectorTerminal_iff (f : E → E) (C η : ℝ) (x U : E) :
    (∀ h ∈ vectorTerminal f C η x, 0 ≤ ⟪h.1,U⟫+h.2) ↔
      (-Real.log (‖f x‖^2) - C) * ‖f x‖^2 ≤ fderiv ℝ (fun y => ‖f y‖^2) x U ∧
      ‖fderiv ℝ f x U‖ ≤ C * ‖f x‖^(1-η) := by
  rw [vectorTerminal,forall_mem_union,terminal_test,forall_mem_image,← norm_by_tests]
  simp only [inner_neg_left,ContinuousLinearMap.adjoint_inner_left,neg_add_eq_sub,sub_nonneg]

variable {S : Set E} {f : E → E} {B : ℕ} {q δ C r η : ℝ} {x u : E}

theorem K_leaf_vector (h : u ∈ K S (vectorTerminal f C η) B q δ 0 r x)
    (hd : 0 ≤ δ*r) :
    (-Real.log (‖f x‖^2) - C) * ‖f x‖^2 - δ*r*‖gradient (fun y => ‖f y‖^2) x‖ ≤
        fderiv ℝ (fun y => ‖f y‖^2) x u ∧
      ‖fderiv ℝ f x u‖ ≤ C * ‖f x‖^(1-η) + δ*r*‖fderiv ℝ f x‖ := by
  constructor
  · apply K_leaf (S := S) (B := B) (q := q) (F := fun y => ‖f y‖^2)
      (δ := δ) (C := C) (r := r) (x := x) (u := u)
    intro g a ht
    rw [test] at ht
    obtain ⟨t,ht,y,hy,he,ha⟩ := ht
    exact h g a (by rw [test]; exact ⟨t,ht,y,Or.inl hy,he,ha⟩)
  rw [← norm_by_tests]
  intro z hz
  let A := fderiv ℝ f x
  have hm : (-(A.adjoint z),C * ‖f x‖^(1-η)) ∈ vectorTerminal f C η x :=
    Or.inr (mem_image_of_mem _ hz)
  have ht : test S (vectorTerminal f C η) B q δ 0 r x (-(A.adjoint z))
      (δ*r*‖-(A.adjoint z)‖ + C * ‖f x‖^(1-η)) := by
    rw [test]
    exact ⟨1,zero_le_one,_,hm,(one_smul _ _).symm,by simp only [one_mul]⟩
  have hu := h _ _ ht
  rw [inner_neg_left,ContinuousLinearMap.adjoint_inner_left,norm_neg] at hu
  have he : ‖A.adjoint z‖ ≤ ‖A‖ := by
    refine (A.adjoint.le_opNorm z).trans ?_
    simpa only [ContinuousLinearMap.adjoint.norm_map] using
      (mul_le_of_le_one_right (norm_nonneg A.adjoint) (mem_closedBall_zero_iff.mp hz))
  change ⟪z,A u⟫ ≤ _ + δ*r*‖A‖
  linarith only [hu,mul_le_mul_of_nonneg_left he hd]

end UniqueCFT.Rigidity.Velocity.Grove
end

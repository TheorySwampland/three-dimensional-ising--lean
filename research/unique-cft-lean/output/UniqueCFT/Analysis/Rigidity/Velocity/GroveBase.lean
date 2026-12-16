module

public import UniqueCFT.Analysis.Rigidity.Velocity.Grove
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Positive scaling of tree tests and the closed convex domains
they define at each depth. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Grove

open Set Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {H : E → Set (E × ℝ)} {B n : ℕ} {q δ r a t : ℝ} {x g : E}

theorem test.smul (h : test S H B q δ n r x g a) (ht : 0 ≤ t) :
    test S H B q δ n r x (t • g) (t*a) := by
  induction n generalizing r x g a with
  | zero =>
    rw [test] at h ⊢
    obtain ⟨s,hs,w,hw,hg,ha⟩ := h
    refine ⟨t*s,mul_nonneg ht hs,w,hw,by rw [hg,smul_smul],?_⟩
    rw [ha,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
    ring
  | succ n ih =>
    rw [test] at h ⊢
    obtain ⟨y,G,b,hb,hg,ha⟩ := h
    refine ⟨y,fun j => t • G j,fun j => t*b j,
      fun j => ⟨(hb j).1,(hb j).2.1,ih (hb j).2.2⟩,by rw [hg,smul_sum],?_⟩
    rw [ha,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
    simp only [real_inner_smul_left,← mul_add,← mul_sum]
    ring

theorem closed (S : Set E) (H : E → Set (E × ℝ)) (B : ℕ) (q δ : ℝ)
    (n : ℕ) (r : ℝ) (x : E) : IsClosed (K S H B q δ n r x) := by
  rw [K,ofPred_forall]
  apply isClosed_iInter
  intro g
  rw [ofPred_forall]
  apply isClosed_iInter
  intro a
  by_cases h : test S H B q δ n r x g a
  · simp only [h,true_implies]
    exact isClosed_le continuous_const ((innerSL ℝ g).continuous.add continuous_const)
  simp [h]

theorem convex (S : Set E) (H : E → Set (E × ℝ)) (B : ℕ) (q δ : ℝ)
    (n : ℕ) (r : ℝ) (x : E) : Convex ℝ (K S H B q δ n r x) := by
  intro u hu v hv s t hs ht he g a h
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  linarith only [mul_nonneg hs (hu g a h),mul_nonneg ht (hv g a h),
    congrArg (fun z => z*a) he]

end UniqueCFT.Rigidity.Velocity.Grove
end

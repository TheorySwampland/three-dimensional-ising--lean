module

public import UniqueCFT.Analysis.Modular.Limit.Eigen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# A two-weight test for the compressed transform

For a matrix block x = pᵢ A pⱼ Ω and its adjoint vector y the two
pairings are related by the diagonal weights. Resolving the two real
projections then gives the eigenvalue b/(a+b).
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Complex ClosedSubmodule
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {K : ClosedSubmodule ℝ E} {x y : E} {a b : ℝ}

private theorem proj_balance (hm : x+y ∈ K) (hp : 0 < a+b)
    (h : ∀ z ∈ K, (b : ℂ) * ⟪y,z⟫_ℂ = (a : ℂ) * ⟪z,x⟫_ℂ) :
    proj K x = (b/(a+b)) • (x+y) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K.smul_mem _ hm)
  intro z hz
  have he := congrArg Complex.re (h z hz)
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← inner_real_eq_re_inner,
    ← inner_real_eq_re_inner, real_inner_comm x z] at he
  rw [inner_sub_left, real_inner_smul_left, inner_add_left]
  field_simp
  linarith only [he]

theorem compression_balance (hm : x+y ∈ K) (hn : x-y ∈ K.mulI) (hp : 0 < a+b)
    (h : ∀ z ∈ K, (b : ℂ) * ⟪y,z⟫_ℂ = (a : ℂ) * ⟪z,x⟫_ℂ) :
    compression K x = (b/(a+b)) • x := by
  have hm' : I • x + (-I) • y ∈ K := by
    rw [neg_smul, ← sub_eq_add_neg, ← smul_sub]
    simpa only [mulI_mulI_eq] using mulI_mem hn
  have hh (z : E) (hz : z ∈ K) :
      (b : ℂ) * ⟪(-I) • y,z⟫_ℂ = (a : ℂ) * ⟪z,I • x⟫_ℂ := by
    rw [inner_smul_left, inner_smul_right, map_neg, Complex.conj_I, neg_neg,
      mul_left_comm, h z hz, mul_left_comm]
  have he := congrArg ((-I) • ·) (proj_balance hm' hp hh)
  rw [proj_I, ← mul_smul, neg_mul, I_mul_I, neg_neg, one_smul,
    smul_comm (-I), neg_smul I y, ← sub_eq_add_neg, ← smul_sub, ← mul_smul, neg_mul,
    I_mul_I, neg_neg, one_smul] at he
  rw [compression_apply, proj_balance hm hp h, he]
  module

end UniqueCFT.Modular
end

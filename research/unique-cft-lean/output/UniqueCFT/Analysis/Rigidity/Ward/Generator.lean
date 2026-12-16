module

public import UniqueCFT.Analysis.Rigidity.Ward.Logarithm
import Mathlib.Analysis.Calculus.MeanValue

/-! Normalize a unipotent step in logarithmic time. Intertwining at
one step holds for the nilpotent generator itself, hence at every
real time. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Finset

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {τ : ℝ} {m : ℕ} {U : E →L[ℝ] E} {V : F →L[ℝ] F}

def generator (τ : ℝ) (m : ℕ) (U : E →L[ℝ] E) : E →L[ℝ] E :=
  τ⁻¹ • logStep m U

theorem generator_nilpotent (h : (U-1)^m = 0) : IsNilpotent (generator τ m U) := by
  have hv : (1-U)^m = 0 := by rw [← neg_sub,neg_pow,h,mul_zero]
  exact ⟨m,by rw [generator,smul_pow,logStep,neg_pow,primitive_nilpotent hv,mul_zero,smul_zero]⟩

theorem generator_step [CompleteSpace E] (ht : τ ≠ 0) (h : (U-1)^m = 0) :
    flow (generator τ m U) τ = U := by
  rw [flow,generator,smul_inv_smul₀ ht,exp_logStep h]

theorem generator_intertwine (τ : ℝ) (m : ℕ) {p : E →L[ℝ] F}
    (h : ∀ x, p (U x) = V (p x)) (x : E) :
    p (generator τ m U x) = generator τ m V (p x) := by
  have he (k : ℕ) (w : E) : p (((1-U)^k) w) = ((1-V)^k) (p w) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',pow_succ' (1-V),mul_apply_eq_comp,mul_apply_eq_comp,
        sub_apply,sub_apply,one_apply_eq_self,one_apply_eq_self,map_sub,h,ih]
  simp only [generator,logStep,primitive,smul_apply,neg_apply,sum_apply,
    map_smul,map_neg,map_sum,he]

variable [CompleteSpace E] [CompleteSpace F]

omit [CompleteSpace F] in
theorem flow_commute (U : E →L[ℝ] E) (t : ℝ) (x : E) :
    flow U t (U x) = U (flow U t x) :=
  DFunLike.congr_fun ((flow_deriv U t).unique (flow_deriv' U t)) x

theorem flow_intertwine {p : E →L[ℝ] F} (h : ∀ x, p (U x) = V (p x)) (t : ℝ) (x : E) :
    p (flow U t x) = flow V t (p x) := by
  have hd (s : ℝ) : HasDerivAt (fun r => twist U V p r x) 0 s := by
    refine (twist_vector U V p s x).congr_deriv ?_
    rw [twist_apply,twist_apply,flow_commute,h,flow_commute,sub_self]
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [twist_zero,twist_apply] at he
  exact (flow_cancel' V t _).symm.trans (congrArg (flow V t) he)

end UniqueCFT.Rigidity.Ward
end

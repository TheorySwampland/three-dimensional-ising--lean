module

public import UniqueCFT.Analysis.Rigidity.Ward.Flow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The scaling flow is polynomial on a nilpotent block. A bilinear
form balancing the generator balances the exponential at every scale. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Finset

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : E →L[ℝ] E} {m : ℕ}

theorem flow_polynomial (hD : D^m = 0) (t : ℝ) :
    flow D t = ∑ i ∈ range m, ((i.factorial:ℝ)⁻¹ * t^i) • D^i := by
  rw [flow,NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  rw [tsum_eq_sum (s := range m)]
  · refine sum_congr rfl fun i _ => ?_
    rw [smul_pow,smul_smul]
  intro i hi
  rw [smul_pow,pow_eq_zero_of_le (not_lt.mp (mt mem_range.mpr hi)) hD,smul_zero,smul_zero]

theorem flow_growth (hD : D^m = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖flow D t‖ ≤ C * (1+|t|)^m := by
  refine ⟨∑ i ∈ range m, (i.factorial:ℝ)⁻¹ * ‖D^i‖,sum_nonneg fun _ _ => by positivity,?_⟩
  intro t
  rw [flow_polynomial hD,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (by positivity),
    mul_right_comm _ (|t|^i)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) (mem_range.mp hi).le)

variable [AddCommGroup V] [Module ℝ V]

theorem balanced_flow (hD : IsNilpotent D) (H : E →ₗ[ℝ] E →ₗ[ℝ] V)
    (hh : ∀ u v, H (D u) v = H u (D v)) (t : ℝ) (u v : E) :
    H (flow D t u) v = H u (flow D t v) := by
  obtain ⟨m,hm⟩ := hD
  have hp (k : ℕ) (x y : E) : H ((D^k) x) y = H x ((D^k) y) := by
    induction k generalizing y with
    | zero => simp
    | succ k ih =>
      conv_lhs => rw [pow_succ',mul_apply_eq_comp,hh,ih]
      rw [pow_succ,mul_apply_eq_comp]
  rw [flow_polynomial hm]
  simp only [sum_apply,smul_apply,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,hp]

end UniqueCFT.Rigidity.Ward
end

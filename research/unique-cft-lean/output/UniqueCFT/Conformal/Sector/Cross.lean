module

public import UniqueCFT.Conformal.Sector.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Finite absolute logarithmic moment controls the displacement in
norm and hence the mixed derivative without a second-moment assumption. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sector

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Modular.Logarithm
open Geometry.Wedge Geometry.Sector Filter MeasureTheory Set
open scoped InnerProductSpace Topology Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω ξ : H} {M N P Q : VonNeumannAlgebra H} {G : Ground H} {F F' : Profile}

open Complex

private theorem origin (h : Regular Ω ξ M) :
    boostAt Ω M (Real.exp 0) ξ = ξ := by
  rw [boostAt_eq h.standardAt,Real.log_exp,unitary_zero]
  rfl

omit [CompleteSpace H] in
private theorem inner_self (x : H) : ⟪x,x⟫_ℂ = ((‖x‖^2 : ℝ) : ℂ) := by
  simp [inner_self_eq_norm_sq_to_K]

theorem Regular.im_slope (h : Regular Ω ξ M) :
    Tendsto (fun t : ℝ => (⟪ξ,boostAt Ω M (Real.exp t) ξ⟫_ℂ).im / t)
      (𝓝[>] 0) (𝓝 (value Ω ξ M)) := by
  have hd := imCLM.hasFDerivAt.comp_hasDerivAt 0 h.derivative
  simpa only [Function.comp_apply,zero_add,origin h,inner_self,imCLM_apply,ofReal_im,
    sub_zero,smul_eq_mul,div_eq_inv_mul,mul_im,I_im,I_re,zero_mul,one_mul,zero_add,
    ofReal_re] using hd.tendsto_slope_zero_right

theorem Regular.square_slope (h : Regular Ω ξ M) :
    Tendsto (fun t : ℝ => ‖boostAt Ω M (Real.exp t) ξ - ξ‖^2 / t)
      (𝓝[>] 0) (𝓝 0) := by
  have hd := reCLM.hasFDerivAt.comp_hasDerivAt 0 h.derivative
  have ht := hd.tendsto_slope_zero_right.const_mul (-2)
  simp only [Function.comp_apply,zero_add,origin h,inner_self,reCLM_apply,ofReal_re,
    smul_eq_mul,mul_re,I_im,I_re,zero_mul,ofReal_im,sub_zero,mul_zero] at ht
  apply ht.congr
  intro t
  rw [norm_sub_rev,norm_sub_sq (𝕜 := ℂ),(boostAt _ _ _).norm_map]
  change _ = (‖ξ‖^2 - 2 * (⟪ξ,boostAt Ω M (Real.exp t) ξ⟫_ℂ).re + ‖ξ‖^2)/t
  ring

theorem Regular.cross (h : Regular Ω ξ M) (k : Regular Ω ξ N) :
    Tendsto (fun t : ℝ => (⟪boostAt Ω M (Real.exp t) ξ-ξ,
      boostAt Ω N (Real.exp t) ξ-ξ⟫_ℂ).im / t) (𝓝[>] 0) (𝓝 0) := by
  have ht := h.square_slope.add k.square_slope
  rw [zero_add] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  rw [abs_div,abs_of_pos hp,← add_div]
  apply div_le_div_of_nonneg_right _ hp.le
  refine (abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  have hm (x y : ℝ) : x * y ≤ x^2 + y^2 := by
    nlinarith only [sq_nonneg (x-y),sq_nonneg x,sq_nonneg y]
  exact hm _ _

end UniqueCFT.Entropy.Sector
end

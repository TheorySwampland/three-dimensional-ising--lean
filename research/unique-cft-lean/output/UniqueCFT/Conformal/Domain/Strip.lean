module

public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! An exponential two-edge bound for a bounded vector-valued holomorphic
function in a strip. The exponential form avoids positivity assumptions
on a boundary supremum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Set Filter Complex
open scoped Topology Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem strip_decay {F : ℂ → E} {a B L : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    (hd : DifferentiableOn ℂ F (im ⁻¹' Ioo 0 a))
    (hc : ContinuousOn F (im ⁻¹' Icc 0 a))
    (hb : ∀ z : ℂ, z.im ∈ Icc 0 a → ‖F z‖ ≤ B)
    (he : ∀ z : ℂ, z.im = 0 → ‖F z‖ ≤ B * Real.exp (-L))
    {z : ℂ} (hz : z.im ∈ Icc 0 a) :
    ‖F z‖ ≤ B * Real.exp (-(L * (1 - z.im / a))) := by
  let w := fun y : ℂ => Complex.exp ((L : ℂ) * (1 + I * y / a))
  let G := fun y : ℂ => w y • F y
  have hw : Differentiable ℂ w := by unfold w; fun_prop
  have hcl : closure (im ⁻¹' Ioo 0 a) ⊆ im ⁻¹' Icc 0 a :=
    closure_minimal (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage continuous_im)
  have hg : DiffContOnCl ℂ G (im ⁻¹' Ioo 0 a) :=
    ⟨hw.differentiableOn.smul hd, hw.continuous.continuousOn.smul (hc.mono hcl)⟩
  have hg' (y : ℂ) : ‖G y‖ = Real.exp (L * (1 - y.im / a)) * ‖F y‖ := by
    unfold G w
    rw [norm_smul, Complex.norm_exp, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      add_re, one_re, div_ofReal_re, I_mul_re, neg_div, sub_eq_add_neg]
  have h₀ (y : ℂ) (hy : y.im = 0) : ‖G y‖ ≤ B := by
    rw [hg', hy, zero_div, sub_zero, mul_one]
    refine (mul_le_mul_of_nonneg_left (he y hy) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have h₁ (y : ℂ) (hy : y.im = a) : ‖G y‖ ≤ B := by
    rw [hg', hy, div_self ha.ne', sub_self, mul_zero, Real.exp_zero, one_mul]
    exact hb y (by rw [hy]; exact ⟨ha.le, le_rfl⟩)
  have hmain : ‖G z‖ ≤ B := by
    refine PhragmenLindelof.horizontal_strip hg ⟨0, by rw [sub_zero]; positivity, 0, ?_⟩
      h₀ h₁ hz.1 hz.2
    refine Asymptotics.isBigO_iff.mpr ⟨Real.exp L * B, ?_⟩
    apply Eventually.filter_mono inf_le_right
    rw [eventually_principal]
    intro y hy
    have hy' : y.im ∈ Ioo 0 a := hy
    simp only [hg', zero_mul, Real.exp_zero, Real.norm_eq_abs, abs_one, mul_one]
    refine mul_le_mul ?_ (hb y (Ioo_subset_Icc_self hy')) (norm_nonneg _) (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    exact mul_le_of_le_one_right hL (sub_le_self _ (div_nonneg hy'.1.le ha.le))
  rw [hg', mul_comm] at hmain
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact hmain

end UniqueCFT.Diamond.Domain
end

module

public import UniqueCFT.Selection.Potential
public import UniqueCFT.Selection.PotentialBound
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-! Pointwise upper bounds by an integrating factor. The polynomial growth
hypothesis is needed only for the samples at integer times. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter Set
open scoped Topology

variable {M : ℝ → ℝ} {a B C : ℝ}

/-- If the derivative controls the excess over a constant, the excess
multiplied by the decaying integrating factor is nondecreasing. -/
private theorem monotone_excess (hC : 0 < C)
    (hd : ∀ t : ℝ, a ≤ t → DifferentiableAt ℝ M t)
    (hm : ∀ t : ℝ, a ≤ t → M t ≤ C * (B + deriv M t)) :
    MonotoneOn (fun t => (M t - C * B) * Real.exp (-(t * C⁻¹))) (Ici a) := by
  let f := fun t => (M t - C * B) * Real.exp (-(t * C⁻¹))
  have hf (t : ℝ) (ht : a ≤ t) :
      HasDerivAt f ((deriv M t - (M t - C * B) / C) * Real.exp (-(t * C⁻¹))) t := by
    have h₁ := (hd t ht).hasDerivAt.sub_const (C * B)
    have h₂ := ((hasDerivAt_id' t).mul_const C⁻¹).neg.exp
    convert h₁.fun_mul h₂ using 1
    simp only [div_eq_mul_inv, Pi.neg_apply]
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Ici a)
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  have hat : a ≤ t := interior_subset ht
  change 0 ≤ deriv f t
  rw [(hf t hat).deriv]
  exact mul_nonneg (sub_nonneg.mpr ((div_le_iff₀ hC).mpr (by linarith only [hm t hat])))
    (Real.exp_pos _).le

/-- The pointwise upper estimate follows from the differential inequality
and polynomial growth. The upper constant is independent of time. -/
theorem bound_of_differential (hC : 0 < C)
    (hd : ∀ t : ℝ, a ≤ t → DifferentiableAt ℝ M t)
    (hm : ∀ t : ℝ, a ≤ t → M t ≤ C * (B + deriv M t))
    (hp : PolynomialUpper (sample M)) :
    ∀ t : ℝ, a ≤ t → M t ≤ C * B := by
  intro t ht
  let q := Real.exp C⁻¹
  have hq : 1 < q := Real.one_lt_exp_iff.mpr (inv_pos.mpr hC)
  obtain ⟨K, d, hK⟩ := hp
  have hlim : Tendsto (fun n : ℕ => (K * (n : ℝ) ^ d - C * B) / q ^ n) atTop (𝓝 0) := by
    have h₁ := (tendsto_pow_const_div_const_pow_of_one_lt d hq).const_mul K
    have h₂ := (tendsto_pow_const_div_const_pow_of_one_lt 0 hq).const_mul (C * B)
    simpa only [pow_zero, ← mul_div_assoc, mul_one, mul_zero, sub_self, ← sub_div] using h₁.sub h₂
  have hb : (M t - C * B) * Real.exp (-(t * C⁻¹)) ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [hK, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop t)] with n hn htn
    have hmono := monotone_excess hC hd hm (show t ∈ Ici a from ht)
      (show (n : ℝ) ∈ Ici a from ht.trans htn) htn
    dsimp only at hmono
    rw [Real.exp_neg ((n : ℝ) * C⁻¹), Real.exp_natCast_mul, ← div_eq_mul_inv] at hmono
    exact hmono.trans (div_le_div_of_nonneg_right
      (sub_le_sub_right hn (C * B)) (pow_pos (zero_lt_one.trans hq) _).le)
  by_contra! hlt
  exact hb.not_gt (mul_pos (sub_pos.mpr hlt) (Real.exp_pos _))

/-- The pointwise differential bound on a single dominating table supplies
cofinal bounds for every sufficiently fine table. -/
theorem cofinal_of_dominating_table {F : ℕ → ℝ → ℝ} (hC : 0 < C)
    (hd : ∀ t : ℝ, a ≤ t → DifferentiableAt ℝ M t)
    (hm : ∀ t : ℝ, a ≤ t → M t ≤ C * (B + deriv M t))
    (hp : PolynomialUpper (sample M))
    (hdom : ∀ᶠ k in atTop, sample (F k) ≤ᶠ[atTop] sample M) :
    ∀ᶠ k in atTop, CofinalBound (sample (F k)) := by
  have hu := bound_of_differential hC hd hm hp
  have hb : CofinalBound (sample M) := ⟨C * B,
    (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop a)).mono
      fun n hn => hu n hn).frequently⟩
  exact hdom.mono fun _ hk => hb.mono hk

end UniqueCFT.Selection
end

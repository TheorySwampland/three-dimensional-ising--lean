module

public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rigidity of entire functions of period one below the first Fourier
frequency. Multiplication by the exponential coordinate gives a function
vanishing at the upper end of the strip. Holomorphicity of the cusp
function then gives a full exponential of decay. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Filter Function Function.Periodic
open scoped Real Topology

variable {f : ℂ → ℂ} {A C : ℝ}

private theorem upper_bound_of_growth (hf : Differentiable ℂ f) (hp : Periodic f 1)
    (hC : 0 < C) (hA : 0 ≤ A) (ht : A < 2 * π)
    (hb : ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ C * Real.exp (A * z.im)) :
    ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ M := by
  let g := fun z => f z * qParam 1 z
  have hg : Differentiable ℂ g := hf.mul differentiable_qParam
  have hpg : Periodic g ((1 : ℝ) : ℂ) := by
    intro z
    simp only [g, Complex.ofReal_one, hp z, qParam, div_one, mul_add, mul_one]
    rw [Complex.exp_periodic]
  have him : Tendsto Complex.im (comap Complex.im atTop) atTop := tendsto_comap
  have hz : ZeroAtFilter (comap Complex.im atTop) g := by
    have he : Tendsto (fun z : ℂ => C * Real.exp ((A - 2 * π) * z.im))
        (comap Complex.im atTop) (𝓝 0) := by
      simpa only [comp_def, mul_zero] using
        (Real.tendsto_exp_atBot.comp (him.const_mul_atTop_of_neg (sub_neg.mpr ht))).const_mul C
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he)
    filter_upwards [him.eventually (eventually_ge_atTop (0 : ℝ))] with z hz
    unfold g
    rw [norm_mul, norm_qParam, div_one]
    refine (mul_le_mul_of_nonneg_right (hb z hz) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  obtain ⟨B, hB⟩ := (exp_decay_of_zero_at_inf zero_lt_one hpg
    (Eventually.of_forall hg) hz).bound
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (eventually_comap.mp hB)
  refine ⟨max B (C * Real.exp (A * Y)), fun z hzi => ?_⟩
  rcases le_total Y z.im with hy | hy
  · have h := hY z.im hy z rfl
    simp only [g, norm_mul, norm_qParam, Real.norm_of_nonneg (Real.exp_pos _).le] at h
    exact ((mul_le_mul_iff_left₀ (Real.exp_pos _)).mp h).trans (le_max_left _ _)
  · exact (hb z hzi).trans ((mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy hA)) hC.le).trans (le_max_right _ _))

/-- The first possible nonconstant frequency is `2π`. -/
theorem periodic_rigidity_subcritical (hf : Differentiable ℂ f) (hp : Periodic f 1)
    (hC : 0 < C) (hA : 0 ≤ A) (ht : A < 2 * π)
    (hb : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖f z‖ ≤ C * Real.exp (A * |z.im|))
    (z : ℂ) : f z = f 0 := by
  have h (w : ℂ) : ‖f w‖ ≤ C * Real.exp (A * |w.im|) := by
    let u := w - (⌊w.re⌋ : ℂ)
    have hur : u.re = Int.fract w.re := by simp [u]
    have hui : u.im = w.im := by simp [u]
    have hfu : f u = f w := by simpa only [mul_one] using hp.sub_int_mul_eq (x := w) ⌊w.re⌋
    have hu := hb u (hur.symm ▸ Int.fract_nonneg _) (hur.symm ▸ (Int.fract_lt_one _).le)
    rwa [hui, hfu] at hu
  obtain ⟨B, hB⟩ := upper_bound_of_growth hf hp hC hA ht
    (fun w hw => by simpa only [abs_of_nonneg hw] using h w)
  have hp' : Periodic (fun w => f (-w)) 1 := by
    intro w
    change f (-(w + 1)) = f (-w)
    rw [neg_add, ← sub_eq_add_neg]
    exact hp.sub_eq _
  obtain ⟨D, hD⟩ := upper_bound_of_growth (hf.comp differentiable_neg) hp' hC hA ht
    (fun w hw => by simpa only [Function.comp_apply, Complex.neg_im, abs_neg, abs_of_nonneg hw] using h (-w))
  refine hf.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.mpr ⟨max B D, ?_⟩) z 0
  rintro _ ⟨w, rfl⟩
  rcases le_total 0 w.im with hw | hw
  · exact (hB w hw).trans (le_max_left _ _)
  · have hu := hD (-w) (by rw [Complex.neg_im]; exact neg_nonneg.mpr hw)
    simpa only [Function.comp_apply, neg_neg] using hu.trans (le_max_right B D)

/-- The strip bound used in the modular orbit argument. -/
theorem periodic_rigidity (hf : Differentiable ℂ f) (hp : Function.Periodic f 1)
    (hC : 0 < C)
    (hb : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖f z‖ ≤ C * Real.exp (Real.pi * |z.im|))
    (z : ℂ) : f z = f 0 :=
  periodic_rigidity_subcritical hf hp hC Real.pi_pos.le (by linarith [Real.pi_pos]) hb z

end UniqueCFT.Modular
end

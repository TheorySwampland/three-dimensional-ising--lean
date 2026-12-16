module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Estimate a finite observation by testing it against translated smooth
windows and averaging a family of directional differences. The error in
the test enters with the mass of the position region, not the dimension
of the observation space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory Filter

variable {Y W : Type*} [MeasurableSpace Y] [MeasurableSpace W]
  {μ : Measure Y} {ν : Measure W} [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
  {A ε : ℝ}

/-- A pointwise quadratic estimate for an approximate average. -/
theorem approx_sq_le {a : ℝ} {f : W → ℝ} (hf : MemLp f 2 ν)
    (he : |a - ∫ w, f w ∂ν| ≤ ε) :
    a ^ 2 ≤ (∫ w, f w ^ 2 ∂ν) + ε * (a ^ 2 + 1) := by
  have hi := (hf.integrable (by norm_num)).const_mul (2 * a)
  have hu : 2 * a * (∫ w, f w ∂ν) - a ^ 2 ≤ ∫ w, f w ^ 2 ∂ν := by
    have h := integral_mono (hi.sub' (integrable_const (a ^ 2))) hf.integrable_sq
      (fun w => show 2 * a * f w - a ^ 2 ≤ f w ^ 2 by nlinarith [sq_nonneg (a - f w)])
    simpa only [integral_sub hi (integrable_const (a ^ 2)), integral_const_mul,
      integral_const, probReal_univ, one_smul] using h
  have he₀ := (abs_nonneg _).trans he
  have h₁ : 2 * a * (a - ∫ w, f w ∂ν) ≤ 2 * |a| * ε := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  have h₂ : 2 * |a| * ε ≤ ε * (a ^ 2 + 1) := by
    rw [mul_comm ε]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_abs a, sq_nonneg (|a| - 1)]) he₀
  linarith

/-- Integrate the pointwise estimate over the exterior and good
configurations. The probability space may include both the deformation
parameter and a translation used in the test. -/
theorem average_sq_le {f : Y → ℝ} {V : Y × W → ℝ} (hf : MemLp f 2 μ)
    (hV : MemLp V 2 (μ.prod ν))
    (hfit : ∀ᵐ y ∂μ, |f y - ∫ w, V (y, w) ∂ν| ≤ ε)
    (hbound : ∀ᵐ w ∂ν, (∫ y, V (y, w) ^ 2 ∂μ) ≤ A) :
    (∫ y, f y ^ 2 ∂μ) ≤ A + ε * ((∫ y, f y ^ 2 ∂μ) + μ.real Set.univ) := by
  have hV₂ := hV.integrable_sq
  have hi := hV.integrable (by norm_num)
  have hg := hV₂.integral_prod_left
  have h₁ : (∫ y, ∫ w, V (y, w) ^ 2 ∂ν ∂μ) ≤ A := by
    rw [integral_integral_swap (f := fun y w => V (y, w) ^ 2) hV₂]
    have hb := integral_mono_ae hV₂.integral_prod_right (integrable_const A) hbound
    simpa only [integral_const, probReal_univ, one_smul] using hb
  have h₂ := (hf.integrable_sq.add (integrable_const (1 : ℝ))).const_mul ε
  refine (integral_mono_ae hf.integrable_sq (hg.add h₂) ?_).trans ?_
  · filter_upwards [hfit, hi.prod_right_ae, hV₂.prod_right_ae] with y hy hys hy₂
    exact approx_sq_le ((memLp_two_iff_integrable_sq hys.aestronglyMeasurable).mpr hy₂) hy
  · simp only [Pi.add_apply] at h₂ ⊢
    rw [integral_add hg h₂, integral_const_mul, integral_add hf.integrable_sq
      (integrable_const (1 : ℝ)), integral_const, smul_eq_mul, mul_one]
    exact add_le_add_left h₁ _

/-- A tolerance depending only on the target bound and the volume
works on all meshes. -/
theorem exists_tolerance {c V : ℝ} (hA : 0 ≤ A) (hV : 0 ≤ V) (hc : A < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a v : ℝ, v ≤ V → a ≤ A + ε * (a + v) → a < c := by
  have h : 0 < c + V + 1 := by linarith
  let ε := (c - A) / (c + V + 1)
  have he : 0 < ε := div_pos (sub_pos.mpr hc) h
  have he' : ε < 1 := (div_lt_one h).mpr (by linarith)
  have heq : ε * (c + V + 1) = c - A := div_mul_cancel₀ _ h.ne'
  refine ⟨ε, he, fun a v hv ha => ?_⟩
  by_contra! hab
  linarith [mul_nonneg (sub_nonneg.mpr he'.le) (sub_nonneg.mpr hab),
    mul_le_mul_of_nonneg_left hv he.le]

end UniqueCFT.Probe
end

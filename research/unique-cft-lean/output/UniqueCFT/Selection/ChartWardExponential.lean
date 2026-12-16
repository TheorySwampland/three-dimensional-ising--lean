module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-! The defect of an intertwiner after a bounded time. The integral
identity is valid in a Banach algebra. Uniformity on bounded sets of
generators below uses compactness of closed balls. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.ChartWard

open NormedSpace Set
open scoped Interval

variable {M : Type*} [NormedRing M] [NormedAlgebra ℝ M] [CompleteSpace M]

/-- Duhamel formula for the difference of two actions on a fixed element. -/
theorem exp_defect (A B H : M) (τ : ℝ) :
    H * exp (τ • A) - exp (τ • B) * H =
      ∫ s in (0 : ℝ)..τ, exp (s • B) * (H * A - B * H) * exp ((τ - s) • A) := by
  let f := fun s : ℝ => -(exp (s • B) * H * exp ((τ - s) • A))
  let g := fun s : ℝ => exp (s • B) * (H * A - B * H) * exp ((τ - s) • A)
  have hd (s : ℝ) : HasDerivAt f (g s) s := by
    have hl := (hasDerivAt_exp_smul_const B s).mul_const H
    have hr := (hasDerivAt_exp_smul_const' A (τ - s)).scomp s
      ((hasDerivAt_id' s).const_sub τ)
    have hh := (hl.fun_mul hr).neg
    simpa only [f, g, Function.comp_def, Pi.neg_def, neg_smul, one_smul, mul_neg, neg_mul,
      neg_add, neg_neg, mul_add, add_mul, sub_eq_add_neg, mul_assoc, add_comm] using hh
  have hc (D : M) : Continuous (fun s : ℝ => exp (s • D)) :=
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_exp_smul_const D s).continuousAt
  have hg : Continuous g := ((hc B).mul continuous_const).mul
    ((hc A).comp (continuous_const.sub continuous_id'))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hg.intervalIntegrable 0 τ)
  simpa only [f, g, sub_self, zero_smul, exp_zero, one_mul, mul_one, sub_zero,
    neg_sub_neg] using hi.symm

/-- An operator bound on either side of the integral gives a quantitative
estimate without any commutativity assumption. -/
theorem norm_exp_defect_le (A B H : M) {τ C : ℝ} (hτ : 0 ≤ τ)
    (hA : ∀ s ∈ Icc 0 τ, ‖exp (s • A)‖ ≤ C)
    (hB : ∀ s ∈ Icc 0 τ, ‖exp (s • B)‖ ≤ C) :
    ‖H * exp (τ • A) - exp (τ • B) * H‖ ≤ (C ^ 2 * τ) * ‖H * A - B * H‖ := by
  rw [exp_defect]
  have hC := (norm_nonneg _).trans (hA 0 (left_mem_Icc.mpr hτ))
  let Z := H * A - B * H
  have hi (s : ℝ) (hs : s ∈ Ι 0 τ) :
      ‖exp (s • B) * Z * exp ((τ - s) • A)‖ ≤ C * ‖Z‖ * C := by
    rw [uIoc_of_le hτ] at hs
    have h₁ := hB s ⟨hs.1.le, hs.2⟩
    have h₂ := hA (τ - s) ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1.le⟩
    exact (norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)))
      h₂ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)))
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hi).trans_eq ?_
  rw [sub_zero, abs_of_nonneg hτ]
  dsimp only [Z]
  ring

/-- A common bound on the generators suffices for a common comparison
constant. No bound on the intertwiner is required here. -/
theorem uniform_exp_defect (M : Type*) [NormedRing M] [NormedAlgebra ℝ M]
    [CompleteSpace M] [ProperSpace M] {τ : ℝ} (hτ : 0 ≤ τ) (K : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ A B H : M, ‖A‖ ≤ K → ‖B‖ ≤ K →
      ‖H * exp (τ • A) - exp (τ • B) * H‖ ≤ C * ‖H * A - B * H‖ := by
  have hc : Continuous (exp : M → M) := by
    let +nondep : NormedAlgebra ℚ M := .restrictScalars ℚ ℝ M
    exact exp_continuous
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : M) (τ * K)).exists_bound_of_continuousOn
    hc.continuousOn
  have hb (D : M) (hD : ‖D‖ ≤ K) (s : ℝ) (hs : s ∈ Icc 0 τ) : ‖exp (s • D)‖ ≤ C := by
    apply hC
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact mul_le_mul hs.2 hD (norm_nonneg _) hτ
  exact ⟨C ^ 2 * τ, mul_nonneg (sq_nonneg _) hτ, fun A B H hA hB =>
    norm_exp_defect_le A B H hτ (hb A hA) (hb B hB)⟩

end UniqueCFT.Selection.ChartWard
end

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The two-sided exponential smoothing kernel is a Green kernel.
A compact time test can therefore be recovered by a second-order
correction to the test against the smoothed potential. The proof computes
both primitives explicitly, keeping the jump at the insertion point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Set
open scoped ContDiff Interval

/-- Two-sided exponential time kernel of rate α. -/
def timeKernel (α s : ℝ) : ℝ := (α / 2) * Real.exp (-α * |s|)

/-- Test against the smoothed potential corresponding to a raw test φ. -/
def correctedTest (α : ℝ) (φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  φ s - deriv (deriv φ) s / α ^ 2

/-- A twice continuously differentiable time test supported on the unit
interval about zero, with vanishing first derivative at its endpoints. -/
structure TimeTest (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 φ
  zero : ∀ x, 1 ≤ |x| → φ x = 0 ∧ deriv φ x = 0
  mass : (∫ x in (-1 : ℝ)..1, φ x) = 1

variable {φ : ℝ → ℝ} {α : ℝ}

/-- The correction is continuous even though its sign need not be positive. -/
theorem TimeTest.continuous_corrected (h : TimeTest φ) (α : ℝ) :
    Continuous (correctedTest α φ) := by
  have h' : ContDiff ℝ 1 (deriv φ) := h.smooth.deriv'
  have h'' : ContDiff ℝ 0 (deriv (deriv φ)) := h'.deriv'
  exact h.smooth.continuous.sub (h''.continuous.div_const _)

/-- The correction preserves the total mass of the test. -/
theorem TimeTest.mass_corrected (h : TimeTest φ) (α : ℝ) :
    (∫ x in (-1 : ℝ)..1, correctedTest α φ x) = 1 := by
  have h' : ContDiff ℝ 1 (deriv φ) := h.smooth.deriv'
  have h'' : ContDiff ℝ 0 (deriv (deriv φ)) := h'.deriv'
  have hi := h''.continuous.intervalIntegrable (μ := volume) (-1) 1
  unfold correctedTest
  rw [intervalIntegral.integral_sub (h.smooth.continuous.intervalIntegrable _ _)
      ((h''.continuous.div_const _).intervalIntegrable _ _),
    intervalIntegral.integral_div, h.mass, intervalIntegral.integral_deriv_eq_sub
      (fun x _ => h'.differentiable (by norm_num) x) hi,
    (h.zero 1 (by simp)).2, (h.zero (-1) (by simp)).2, sub_self, zero_div, sub_zero]

private def branchPrimitive (α σ y : ℝ) (φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (σ * φ s - deriv φ s) / α ^ 2 * (α / 2 * Real.exp (σ * (s - y)))

private theorem branch_derivative (h : TimeTest φ) (hα : 0 < α) {σ : ℝ}
    (hσ : σ = α ∨ σ = -α) (y s : ℝ) :
    HasDerivAt (branchPrimitive α σ y φ)
      (correctedTest α φ s * (α / 2 * Real.exp (σ * (s - y)))) s := by
  have h' : ContDiff ℝ 1 (deriv φ) := h.smooth.deriv'
  have hd := (h.smooth.differentiable (by norm_num) s).hasDerivAt
  have hd' := (h'.differentiable (by norm_num) s).hasDerivAt
  have h₁ := ((hd.const_mul σ).sub hd').div_const (α ^ 2)
  have h₂ := ((((hasDerivAt_id' s).sub_const y).const_mul σ).exp).const_mul (α / 2)
  convert h₁.fun_mul h₂ using 1
  · rfl
  simp only [Pi.sub_apply, correctedTest]
  rcases hσ with rfl | rfl <;> field_simp <;> ring

private theorem branch_integral (h : TimeTest φ) (hα : 0 < α)
    {a b y σ : ℝ} (hab : a ≤ b) (hσ : σ = α ∨ σ = -α)
    (hs : ∀ s ∈ Icc a b, -α * |s - y| = σ * (s - y)) :
    (∫ s in a..b, correctedTest α φ s * timeKernel α (s - y)) =
      branchPrimitive α σ y φ b - branchPrimitive α σ y φ a := by
  have hc : Continuous (fun s => correctedTest α φ s * timeKernel α (s - y)) :=
    (h.continuous_corrected α).mul (by unfold timeKernel; fun_prop)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ (hc.intervalIntegrable _ _)
  rw [uIcc_of_le hab]
  intro s hs'
  unfold timeKernel
  rw [hs s hs']
  exact branch_derivative h hα hσ y s

private theorem left_integral (h : TimeTest φ) (hα : 0 < α)
    {a b y : ℝ} (hab : a ≤ b) (hby : b ≤ y) :
    (∫ s in a..b, correctedTest α φ s * timeKernel α (s - y)) =
      branchPrimitive α α y φ b - branchPrimitive α α y φ a := by
  apply branch_integral h hα hab (.inl rfl)
  intro s hs
  rw [abs_of_nonpos (sub_nonpos.mpr (hs.2.trans hby))]
  ring

private theorem right_integral (h : TimeTest φ) (hα : 0 < α)
    {a b y : ℝ} (hab : a ≤ b) (hya : y ≤ a) :
    (∫ s in a..b, correctedTest α φ s * timeKernel α (s - y)) =
      branchPrimitive α (-α) y φ b - branchPrimitive α (-α) y φ a := by
  apply branch_integral h hα hab (.inr rfl)
  intro s hs
  rw [abs_of_nonneg (sub_nonneg.mpr (hya.trans hs.1))]

/-- Pointwise inversion of exponential smoothing on compact tests. -/
theorem TimeTest.green (h : TimeTest φ) (hα : 0 < α) (y : ℝ) :
    (∫ s in (-1 : ℝ)..1, correctedTest α φ s * timeKernel α (s - y)) = φ y := by
  have hneg (σ : ℝ) : branchPrimitive α σ y φ (-1) = 0 := by
    simp [branchPrimitive, (h.zero (-1) (by simp)).1, (h.zero (-1) (by simp)).2]
  have hpos (σ : ℝ) : branchPrimitive α σ y φ 1 = 0 := by
    simp [branchPrimitive, (h.zero 1 (by simp)).1, (h.zero 1 (by simp)).2]
  by_cases hy : 1 ≤ |y|
  · rw [(h.zero y hy).1]
    rcases le_abs.mp hy with h₁ | h₂
    · rw [left_integral h hα (by norm_num) h₁, hpos, hneg, sub_self]
    · rw [right_integral h hα (by norm_num) (show y ≤ -1 by linarith), hpos, hneg, sub_self]
  obtain ⟨h₁, h₂⟩ := abs_lt.mp (lt_of_not_ge hy)
  have hc : Continuous (fun s => correctedTest α φ s * timeKernel α (s - y)) :=
    (h.continuous_corrected α).mul (by unfold timeKernel; fun_prop)
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (-1) y) (hc.intervalIntegrable _ 1),
    left_integral h hα h₁.le le_rfl, right_integral h hα h₂.le le_rfl,
    hneg, hpos]
  simp only [branchPrimitive, sub_self, mul_zero, Real.exp_zero]
  field_simp
  ring

end UniqueCFT.Selection
end

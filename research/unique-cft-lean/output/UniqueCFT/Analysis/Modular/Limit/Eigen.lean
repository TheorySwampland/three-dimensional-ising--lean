module

public import UniqueCFT.Analysis.Modular.Limit.Window
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith

/-!
# The exact time phase on a spectral window

The eigenvector relation for the bounded transform suffices whenever
the window is nonzero. Only a bounded exponential is evaluated.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Complex
open scoped Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {K : ClosedSubmodule ℝ E} {x : E} {r : ℝ}

theorem exp_eigen {T : E →L[ℂ] E} {z : ℂ} (h : T x = z • x) :
    NormedSpace.exp T x = Complex.exp z • x := by
  have hx (n : ℕ) : (T^n) x = (z^n) • x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, mul_apply_eq_comp, h, map_smul, ih, smul_smul, mul_comm z]
  have ht := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) T).mapL
    (ContinuousLinearMap.apply ℂ E x)
  have hz := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z).smul_const x
  rw [Complex.exp_eq_exp_ℂ]
  apply ht.unique
  simpa only [ContinuousLinearMap.apply_apply, smul_apply, hx, smul_smul,
    smul_eq_mul] using hz

def frequencyPhase (t r : ℝ) : ℂ :=
  Complex.exp (I * (t * ((Real.log r - Real.log (1-r)) / (2*π)) : ℝ))

theorem window_eigen (h : compression K x = r • x) (n : ℕ) :
    window K n x = middle n r • x :=
  cfc_eigen (compression_selfAdjoint K) h (middle_continuous n)

theorem clipped_window (h : compression K x = r • x) (n : ℕ) (t : ℝ) :
    clipped K n t (window K n x) = frequencyPhase t r • window K n x := by
  rw [window_eigen h n]
  by_cases hm : middle n r = 0
  · rw [hm, zero_smul, map_zero, smul_zero]
  obtain ⟨h₁,h₂⟩ := middle_support hm
  have ha : clip n r = r := by rw [clip, min_eq_left (by linarith), max_eq_right h₁.le]
  have hb : clip n (1-r) = 1-r := by rw [clip, min_eq_left (by linarith),
    max_eq_right (by linarith)]
  have he : clipped K n t x = frequencyPhase t r • x := by
    unfold clipped frequencyPhase
    apply exp_eigen
    rw [smul_apply, smul_apply, cfc_eigen (compression_selfAdjoint K) h (frequency_continuous _),
      frequency, ha, hb, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul,
      Complex.ofReal_mul, mul_comm _ I, mul_assoc]
  rw [← Complex.coe_smul, map_smul, he, smul_comm]

end UniqueCFT.Modular
end

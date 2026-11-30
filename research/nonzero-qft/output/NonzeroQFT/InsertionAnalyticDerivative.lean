module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Tactic.FieldSimp

/-! Differentiation of the shifted factorial series for insertion vectors. -/

@[expose] public section
noncomputable section

namespace NonzeroQFT

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The factorial series of a sequence of vectors, starting at index `m`. -/
def insertionAnalyticVector (v : ℕ → H) (m : ℕ) (z : ℂ) : H :=
  ∑' n : ℕ, (z ^ n / (n.factorial : ℂ)) • v (n + m)

/-- The series at zero is the vector at the starting index. -/
@[simp]
theorem insertionAnalyticVector_zero (v : ℕ → H) (m : ℕ) :
    insertionAnalyticVector v m 0 = v m := by
  rw [insertionAnalyticVector, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

/-- An absolutely convergent factorial series on the whole plane differentiates to the
factorial series starting at the next index. -/
theorem insertionAnalyticVector_hasDerivAt [CompleteSpace H] (v : ℕ → H) (m : ℕ)
    (h : ∀ z : ℂ, Summable (fun n : ℕ => ‖(z ^ n / (n.factorial : ℂ)) • v (n + m)‖))
    (z : ℂ) :
    HasDerivAt (insertionAnalyticVector v m) (insertionAnalyticVector v (m + 1) z) z := by
  let p : FormalMultilinearSeries ℂ ℂ H := fun n =>
    ContinuousMultilinearMap.mkPiRing ℂ (Fin n) ((n.factorial : ℂ)⁻¹ • v (n + m))
  have hcoeff (n : ℕ) : p.coeff n = (n.factorial : ℂ)⁻¹ • v (n + m) := by
    simp [p, FormalMultilinearSeries.coeff]
  have hr : p.radius = ⊤ := by
    refine p.radius_eq_top_of_summable_norm fun r => ?_
    refine (h (r : ℝ)).congr fun n => ?_
    simp only [FormalMultilinearSeries.norm_apply_eq_norm_coef, hcoeff, norm_smul,
      norm_div, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg]
    rw [div_eq_mul_inv]
    ac_rfl
  have hsum : p.sum = insertionAnalyticVector v m := by
    funext w
    simp only [FormalMultilinearSeries.sum, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      hcoeff, smul_smul, ← div_eq_mul_inv, insertionAnalyticVector]
  rw [← hsum]
  refine (p.hasDerivAt_sum (by simp [hr] : ‖z‖ₑ < p.radius)).congr_deriv ?_
  rw [insertionAnalyticVector]
  congr 1
  funext n
  rw [hcoeff, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul, Nat.add_right_comm n 1 m]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hn : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn, hf]

end NonzeroQFT
end

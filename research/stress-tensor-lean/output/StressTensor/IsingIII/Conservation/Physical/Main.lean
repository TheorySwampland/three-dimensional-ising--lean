module

public import StressTensor.IsingIII.Conservation.Contact.Slice
public import StressTensor.IsingIII.Conservation.Field.Main
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The classical transfer matrix at positive inverse temperature -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation.Lattice

/-- The two classical bond weights have ratio `exp (-2 * β)`. -/
private theorem field_scale {β : ℝ} (hβ : 0 < β) :
    ∃ h : ℝ, h ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧
      ∀ a b, c * field h a b = (Real.exp (β * (spin a * spin b)) : ℂ) := by
  let p := Real.exp (-2 * β)
  have hp : 0 < p := Real.exp_pos _
  have hl : p < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hp' : 0 < 1 - p := sub_pos.mpr hl
  have hr : 1 < (1 + p) / (1 - p) := (one_lt_div hp').mpr (by linarith)
  let h := Real.log ((1 + p) / (1 - p)) / 2
  have hh : 0 < h := half_pos (Real.log_pos hr)
  have he : Real.exp h / Real.exp (-h) = (1 + p) / (1 - p) := by
    have e : h - -h = Real.log ((1 + p) / (1 - p)) := by
      unfold h
      ring
    rw [← Real.exp_sub, e, Real.exp_log (zero_lt_one.trans hr)]
  have hs : Real.sinh h = p * Real.cosh h := by
    have hs' := (div_eq_div_iff (Real.exp_ne_zero _) hp'.ne').mp he
    rw [Real.sinh_eq, Real.cosh_eq]
    linarith only [hs']
  let c := Real.exp β / Real.cosh h
  have hc : c ≠ 0 := div_ne_zero (Real.exp_ne_zero _) (Real.cosh_pos h).ne'
  have h₁ : c * Real.cosh h = Real.exp β := div_mul_cancel₀ _ (Real.cosh_pos h).ne'
  have h₂ : c * Real.sinh h = Real.exp (-β) := by
    rw [hs, mul_left_comm, h₁]
    unfold p
    rw [← Real.exp_add]
    congr 1
    ring
  refine ⟨h, hh.ne', c, Complex.ofReal_ne_zero.mpr hc, ?_⟩
  intro a b
  cases a <;> cases b <;>
    simp only [field, spin, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      ← Complex.ofReal_mul, h₁, h₂, mul_neg, mul_one, neg_neg]

variable {N : ℕ} [NeZero N]

private theorem diagonal_inverse (β : ℝ) : (D β : Op (Site N)) * D (-β) = 1 := by
  simp only [D, Matrix.diagonal_mul_diagonal, ← Complex.ofReal_mul, ← Real.exp_add,
    neg_mul, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, Matrix.diagonal_one]

private def transferUnit (N : ℕ) [NeZero N] (β h : ℝ) (c : ℂ) (hc : c ≠ 0) :
    (Op (Site N))ˣ where
  val := c • U β h
  inv := c⁻¹ • (B (-h) * D (-β))
  val_inv := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, U,
      mul_assoc, ← mul_assoc (B h), B_mul_neg, one_mul, diagonal_inverse]
  inv_val := by
    have hD : (D (-β) : Op (Site N)) * D β = 1 := by
      simpa only [neg_neg] using diagonal_inverse (N := N) (-β)
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, U,
      mul_assoc, ← mul_assoc (D (-β)), hD, one_mul, B_neg_mul]

/-- The scalar accumulated over the plane recovers the unnormalised
Boltzmann weights, so no factor is lost in the cyclic path sum. -/
theorem slice_nonempty {N : ℕ} [NeZero N] {β : ℝ} (hβ : 0 < β) : Nonempty (Slice N β) := by
  obtain ⟨h, hh, c, hc, he⟩ := field_scale hβ
  let C := ∏ _ : Site N, c
  have hC : C ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => hc)
  refine ⟨⟨transferUnit N β h C hC, ?_, hβ.ne', h, hh, C, hC, rfl⟩⟩
  intro x y
  change (C • U β h) x y = _
  rw [Matrix.smul_apply, smul_eq_mul, U, D, Matrix.diagonal_mul, mul_left_comm,
    mul_add, Real.exp_add, Complex.ofReal_mul, Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod]
  congr 1
  unfold C B
  rw [Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => he (x i) (y i)

end StressTensor.IsingIII.Conservation.Lattice

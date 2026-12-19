module

public import StressTensor.IsingIII.Conservation.Basic
import Mathlib.Tactic.Ring

/-! # Inverse and conjugation for the product of spin-flip kernels -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation

private theorem field_inverse (h : ℝ) (a b : Bool) :
    ∑ c, field h a c * field (-h) c b = if a = b then 1 else 0 := by
  have hc : (Real.cosh h : ℂ) ^ 2 - (Real.sinh h : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
      Real.cosh_sq_sub_sinh_sq, Complex.ofReal_one]
  cases a <;> cases b <;>
    simp only [Fintype.sum_bool, field, Real.cosh_neg, Real.sinh_neg, Complex.ofReal_neg,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
    ring_nf at hc ⊢ <;> exact hc

theorem sinh_two_ne {h : ℝ} (hh : h ≠ 0) : (Real.sinh (2*h) : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero, Real.sinh_eq]
  refine div_ne_zero (sub_ne_zero.mpr ?_) two_ne_zero
  intro he
  exact mul_ne_zero two_ne_zero hh (neg_eq_self.mp (Real.exp_injective he).symm)

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- Summing over the intermediate configuration factors into a product
of two-state sums, one for each site. -/
theorem B_mul_neg (h : ℝ) : (B h : Op ι) * B (-h) = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [B, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : ι) (c : Bool) => field h (x i) c * field (-h) c (y i))]
  simp only [field_inverse]
  by_cases hxy : x = y
  · subst y
    simp
  · rw [ite_eq_right hxy]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem B_neg_mul (h : ℝ) : (B (-h) : Op ι) * B h = 1 := by
  simpa only [neg_neg] using (B_mul_neg (ι := ι) (-h))

theorem rotate_neg_rotate (h : ℝ) (A : Op ι) : rotate (-h) (rotate h A) = A := by
  unfold rotate
  rw [neg_neg, ← mul_assoc, ← mul_assoc, B_neg_mul, one_mul, mul_assoc, B_neg_mul, mul_one]

theorem rotate_mul (h : ℝ) (A C : Op ι) : rotate h (A * C) = rotate h A * rotate h C := by
  unfold rotate
  rw [mul_assoc (B h * A), ← mul_assoc (B (-h)), ← mul_assoc (B (-h)),
    B_neg_mul, one_mul]
  simp only [mul_assoc]

theorem rotate_br (h : ℝ) (A C : Op ι) : rotate h (br A C) = br (rotate h A) (rotate h C) := by
  rw [br, br, ← rotate_mul, ← rotate_mul]
  simp only [rotate, mul_sub, sub_mul]

end StressTensor.IsingIII.Conservation

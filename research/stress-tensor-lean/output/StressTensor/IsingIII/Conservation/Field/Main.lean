module

public import StressTensor.IsingIII.Conservation.Field.Kernel
import Mathlib.Tactic.Ring

/-! # Local action of the spin-flip exponential on a diagonal spin -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation

private theorem field_spin (h : ℝ) (a b : Bool) :
    field h a b * (spin b : ℂ) =
      (Real.cosh (2 * h) : ℂ) * ((spin a : ℂ) * field h a b) -
      (Real.sinh (2 * h) : ℂ) * ((spin a : ℂ) * field h (!a) b) := by
  have hc := congrArg Complex.ofReal (Real.cosh_sub (2 * h) h)
  have hs := congrArg Complex.ofReal (Real.sinh_sub (2 * h) h)
  have hd : 2 * h - h = h := by ring
  simp [hd] at hc hs
  cases a <;> cases b <;> simp [field, spin]
  · simpa only [neg_sub, sub_eq_add_neg, neg_add_rev, neg_neg, add_comm] using congrArg Neg.neg hc
  · simpa only [sub_eq_add_neg, neg_neg, add_comm] using hs
  · simpa only [neg_sub] using congrArg Neg.neg hs
  · exact hc

variable {ι : Type} [DecidableEq ι] [Fintype ι]

private theorem X_mul_entry (i : ι) (A : Op ι) (x y : Cfg ι) :
    (X i * A) x y = A (flip i x) y := by
  simp [X, Matrix.mul_apply]

/-- The product over sites other than `i` is unchanged by the row flip. -/
private theorem B_spin (h : ℝ) (i : ι) :
    B h * Z i = ((Real.cosh (2 * h) : ℂ) • Z i -
      (Real.sinh (2 * h) : ℂ) • (Z i * X i)) * B h := by
  rw [sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc (Z i)]
  ext x y
  simp only [Z, Matrix.mul_diagonal, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_mul, X_mul_entry, B, Matrix.of_apply]
  rw [← Finset.mul_prod_erase _ (fun j => field h (x j) (y j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => field h (flip i x j) (y j)) (Finset.mem_univ i),
      flip_self]
  have he : (∏ j ∈ Finset.univ.erase i, field h (flip i x j) (y j)) =
      ∏ j ∈ Finset.univ.erase i, field h (x j) (y j) :=
    Finset.prod_congr rfl fun j hj => by rw [flip_other (Finset.mem_erase.mp hj).1]
  rw [he]
  convert congrArg (fun w => w * ∏ j ∈ Finset.univ.erase i, field h (x j) (y j))
    (field_spin h (x i) (y i)) using 1 <;> ring

theorem tilt_eq (h : ℝ) (i : ι) :
    tilt h i = (Real.cosh (2 * h) : ℂ) • Z i -
      (Real.sinh (2 * h) : ℂ) • (Z i * X i) := by
  rw [tilt, rotate, B_spin, mul_assoc, B_mul_neg, mul_one]

end StressTensor.IsingIII.Conservation

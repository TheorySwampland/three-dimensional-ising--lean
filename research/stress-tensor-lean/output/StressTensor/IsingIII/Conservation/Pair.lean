module

public import StressTensor.IsingIII.Conservation.Site
public import StressTensor.IsingIII.Conservation.Field.Main
import Mathlib.Tactic.Abel

/-! # Two-site tests

Two sites are separated for an operator when every commutator at one
acts trivially at the other. It is enough to use two generators. Changing
the spin basis independently preserves this test and hence the maximal
column separation detected by a nonzero double commutator.
-/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation

variable {ι : Type} [DecidableEq ι] [Fintype ι] {i j : ι} {A : Op ι} {h : ℝ}

theorem rotate_zero (h : ℝ) : rotate h (0 : Op ι) = 0 := by simp [rotate]

theorem rotate_eq_zero : rotate h A = 0 ↔ A = 0 := by
  constructor
  · intro e
    rw [← rotate_neg_rotate h A, e, rotate_zero]
  · rintro rfl
    exact rotate_zero _

theorem quiet_tilt (hne : i ≠ j) (h : ℝ) : Quiet i (tilt h j) := by
  rw [tilt_eq]
  exact ((quiet_Z hne).smul _).sub (((quiet_Z hne).mul (quiet_X hne)).smul _)

/-- On a diagonal factor, the noncommuting part of a tilted test is a
nonzero multiple of the spin flip, with one diagonal sign. -/
theorem br_tilt_of_diag (h : ℝ) (hd : DiagAt i A) :
    br (tilt h i) A = -(Real.sinh (2*h) : ℂ) • (Z i * br (X i) A) := by
  have hz : Z i * A = A * Z i := sub_eq_zero.mp (br_Z_eq_zero.mpr hd)
  rw [tilt_eq, br, sub_mul, mul_sub, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_smul, hz, ← mul_assoc A (Z i), ← hz,
    br, mul_sub, ← mul_assoc (Z i) (X i), ← mul_assoc (Z i) A, neg_smul, smul_sub]
  abel

theorem Quiet.brTilt (ha : Quiet i A) (h : ℝ) : br (tilt h i) A = 0 := by
  rw [br_tilt_of_diag h ha.1, ha.brX, mul_zero, smul_zero]

theorem quiet_iff_tilt (hh : h ≠ 0) :
    Quiet i A ↔ br (Z i) A = 0 ∧ br (tilt h i) A = 0 := by
  refine ⟨fun ha => ⟨ha.brZ, ha.brTilt h⟩, ?_⟩
  rintro ⟨hz, ht⟩
  refine quiet_iff.mpr ⟨hz, ?_⟩
  rw [br_tilt_of_diag h (br_Z_eq_zero.mp hz)] at ht
  ext x y
  have he := congrArg (fun P : Op ι => P x y) ht
  simp only [Matrix.smul_apply, smul_eq_mul, Z, Matrix.diagonal_mul, Matrix.zero_apply] at he ⊢
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (neg_ne_zero.mpr (sinh_two_ne hh)))).resolve_left
      (Complex.ofReal_ne_zero.mpr (spin_ne_zero _))

theorem rotate_neg_tilt (h : ℝ) (i : ι) : rotate (-h) (tilt h i) = Z i :=
  rotate_neg_rotate h (Z i)

theorem rotate_tilt_neg (h : ℝ) (i : ι) : rotate h (tilt (-h) i) = Z i := by
  simpa only [neg_neg] using rotate_neg_tilt (-h) i

theorem quiet_rotate_iff (hh : h ≠ 0) : Quiet i (rotate h A) ↔ Quiet i A := by
  rw [quiet_iff_tilt hh, quiet_iff_tilt (neg_ne_zero.mpr hh) (A := A)]
  have e₁ : br (Z i) (rotate h A) = rotate h (br (tilt (-h) i) A) := by
    rw [rotate_br, rotate_tilt_neg]
  have e₂ : br (tilt h i) (rotate h A) = rotate h (br (Z i) A) := (rotate_br _ _ _).symm
  rw [e₁, e₂, rotate_eq_zero, rotate_eq_zero, and_comm]

theorem quiet_of_two_diag (hh : h ≠ 0) (hA : DiagAt i A)
    (hB : DiagAt i (rotate (-h) A)) : Quiet i A := by
  refine (quiet_iff_tilt hh).mpr ⟨br_Z_eq_zero.mpr hA, ?_⟩
  rw [← rotate_eq_zero (h := -h), rotate_br, rotate_neg_tilt]
  exact br_Z_eq_zero.mpr hB

def Apart (i j : ι) (A : Op ι) : Prop :=
  Quiet j (br (Z i) A) ∧ Quiet j (br (X i) A)

theorem Apart.symm (ha : Apart i j A) (hne : i ≠ j) : Apart j i A := by
  constructor
  · rw [quiet_iff, br_swap (quiet_Z hne).brZ, br_swap (quiet_Z hne).brX]
    exact ⟨ha.1.brZ, ha.2.brZ⟩
  · rw [quiet_iff, br_swap (quiet_X hne).brZ, br_swap (quiet_X hne).brX]
    exact ⟨ha.1.brX, ha.2.brX⟩

theorem Apart.tilt_left (ha : Apart i j A) (hne : i ≠ j) (h : ℝ) :
    Quiet j (br (tilt h i) A) := by
  have hb := ha.symm hne
  rw [quiet_iff, br_swap (quiet_tilt hne.symm h).brZ, br_swap (quiet_tilt hne.symm h).brX]
  exact ⟨hb.1.brTilt h, hb.2.brTilt h⟩

theorem apart_of_tilt (hh : h ≠ 0) (hne : i ≠ j) (hz : Quiet j (br (Z i) A))
    (ht : Quiet j (br (tilt h i) A)) : Apart i j A := by
  suffices Apart j i A from this.symm hne.symm
  constructor
  · rw [quiet_iff_tilt hh, br_swap (quiet_Z hne).brZ, ← br_swap (quiet_tilt hne.symm h).brZ]
    exact ⟨hz.brZ, ht.brZ⟩
  · rw [quiet_iff_tilt hh, br_swap (quiet_X hne).brZ, ← br_swap (quiet_tilt hne.symm h).brX]
    exact ⟨hz.brX, ht.brX⟩

theorem Apart.rotate (ha : Apart i j A) (hne : i ≠ j) (hh : h ≠ 0) :
    Apart i j (rotate h A) := by
  apply apart_of_tilt hh hne
  · rw [← rotate_tilt_neg h i, ← rotate_br, quiet_rotate_iff hh]
    exact ha.tilt_left hne _
  · rw [tilt, ← rotate_br, quiet_rotate_iff hh]
    exact ha.1

theorem Apart.of_left (ha : Quiet i A) (j : ι) : Apart i j A := by
  rw [Apart, ha.brZ, ha.brX]
  exact ⟨quiet_zero j, quiet_zero j⟩

theorem br_sum {α : Type} (P : Op ι) (s : Finset α) (f : α → Op ι) :
    br P (∑ a ∈ s, f a) = ∑ a ∈ s, br P (f a) := by
  simp only [br, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]

theorem Apart.sum {α : Type} {s : Finset α} {f : α → Op ι}
    (ha : ∀ a ∈ s, Apart i j (f a)) : Apart i j (∑ a ∈ s, f a) := by
  rw [Apart, br_sum, br_sum]
  exact ⟨Quiet.sum fun a h => (ha a h).1, Quiet.sum fun a h => (ha a h).2⟩

theorem Apart.zero_of_diff (ha : Apart i j A) {x y : Cfg ι} (hi : x i ≠ y i)
    (hj : x j ≠ y j) : A x y = 0 := by
  have he := ha.1.1 x y hj
  rw [br_Z] at he
  exact (mul_eq_zero.mp he).resolve_left (spin_sub_ne hi)

theorem Apart.flip_eq (ha : Apart i j A) (hne : i ≠ j) {x y : Cfg ι}
    (hi : x i ≠ y i) : A (flip j x) (flip j y) = A x y := by
  have he := ha.1.2 x y
  rw [br_Z, br_Z, flip_other hne, flip_other hne] at he
  exact mul_left_cancel₀ (spin_sub_ne hi) he

/-- The mixed finite difference in the two common exterior spins vanishes. -/
theorem Apart.mixed (ha : Apart i j A) (x y : Cfg ι) :
    A (flip i (flip j x)) (flip i (flip j y)) - A (flip j x) (flip j y) =
      A (flip i x) (flip i y) - A x y := by
  have he := ha.2.2 x (flip i y)
  rwa [br_X, br_X, flip_comm j i y, flip_flip, flip_flip] at he

end StressTensor.IsingIII.Conservation

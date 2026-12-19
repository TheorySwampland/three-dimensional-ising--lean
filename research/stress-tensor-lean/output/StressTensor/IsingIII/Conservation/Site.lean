module

public import StressTensor.IsingIII.Conservation.Energy
import Mathlib.Tactic.Abel

/-! # Detecting the identity factor at a site

A matrix acts trivially at a site exactly when it commutes with both
the diagonal spin and the spin flip there. The test applies to sums
without requiring a common supporting rectangle for the summands.
-/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation

variable {ι : Type} [DecidableEq ι] {i j : ι} {A C : Op ι}

theorem Supported.quiet {s : Set ι} (h : Supported s A) (hi : i ∉ s) : Quiet i A := by
  constructor
  · exact fun x y hne => h.1 x y fun he => hne (he hi)
  intro x y
  by_cases he : Set.EqOn x y sᶜ
  · apply h.2 _ _ _ _ _ he
    · intro j hj
      exact flip_other (show j ≠ i from fun e => hi (e ▸ hj)) x
    · intro j hj
      exact flip_other (show j ≠ i from fun e => hi (e ▸ hj)) y
    · intro j hj
      simp only [flip, he hj]
  · rw [h.1 x y he, h.1 _ _]
    intro hf
    apply he
    intro j hj
    have e := hf hj
    by_cases hji : j = i
    · simpa [hji] using e
    · simpa [hji] using e

theorem quiet_zero (i : ι) : Quiet i (0 : Op ι) :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem Quiet.sum {α : Type} {s : Finset α} {f : α → Op ι}
    (h : ∀ a ∈ s, Quiet i (f a)) : Quiet i (∑ a ∈ s, f a) := by
  constructor
  · intro x y hne
    rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun a ha => (h a ha).1 x y hne
  intro x y
  rw [Matrix.sum_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun a ha => (h a ha).2 x y

theorem Quiet.sub (hA : Quiet i A) (hC : Quiet i C) : Quiet i (A - C) := by
  constructor
  · intro x y hne
    rw [Matrix.sub_apply, hA.1 x y hne, hC.1 x y hne, sub_self]
  intro x y
  rw [Matrix.sub_apply, Matrix.sub_apply, hA.2, hC.2]

theorem Quiet.smul (hA : Quiet i A) (c : ℂ) : Quiet i (c • A) := by
  constructor
  · intro x y hne
    rw [Matrix.smul_apply, hA.1 x y hne, smul_zero]
  intro x y
  rw [Matrix.smul_apply, Matrix.smul_apply, hA.2]

variable [Fintype ι]

theorem X_mul (i : ι) (A : Op ι) (x y : Cfg ι) :
    (X i * A) x y = A (flip i x) y := by
  simp [X, Matrix.mul_apply]

theorem mul_X (i : ι) (A : Op ι) (x y : Cfg ι) :
    (A * X i) x y = A x (flip i y) := by
  have h (z : Cfg ι) : flip i z = y ↔ z = flip i y :=
    ⟨fun e => by rw [← e, flip_flip], fun e => by rw [e, flip_flip]⟩
  simp [X, Matrix.mul_apply, h]

theorem br_X (i : ι) (A : Op ι) (x y : Cfg ι) :
    br (X i) A x y = A (flip i x) y - A x (flip i y) := by
  rw [br, Matrix.sub_apply, X_mul, mul_X]

theorem br_Z (i : ι) (A : Op ι) (x y : Cfg ι) :
    br (Z i) A x y = ((spin (x i) : ℂ) - spin (y i)) * A x y := by
  rw [br, Matrix.sub_apply, Z, Matrix.diagonal_mul, Matrix.mul_diagonal,
    sub_mul, mul_comm (A x y)]

theorem spin_sub_ne {a b : Bool} (hne : a ≠ b) : (spin a : ℂ) - spin b ≠ 0 :=
  sub_ne_zero.mpr fun e => hne (spin_injective (Complex.ofReal_injective e))

theorem br_Z_eq_zero : br (Z i) A = 0 ↔ DiagAt i A := by
  constructor
  · intro h x y hne
    have he := congrArg (fun P : Op ι => P x y) h
    change br (Z i) A x y = 0 at he
    rw [br_Z] at he
    exact (mul_eq_zero.mp he).resolve_left (spin_sub_ne hne)
  intro h
  ext x y
  rw [br_Z]
  by_cases he : x i = y i
  · rw [he, sub_self, zero_mul, Matrix.zero_apply]
  · rw [h x y he, mul_zero, Matrix.zero_apply]

theorem br_X_eq_zero :
    br (X i) A = 0 ↔ ∀ x y, A (flip i x) (flip i y) = A x y := by
  constructor
  · intro h x y
    have he := br_X i A x (flip i y)
    rw [h, Matrix.zero_apply, flip_flip] at he
    exact sub_eq_zero.mp he.symm
  intro h
  ext x y
  rw [br_X, Matrix.zero_apply, sub_eq_zero]
  simpa only [flip_flip] using h x (flip i y)

theorem quiet_iff : Quiet i A ↔ br (Z i) A = 0 ∧ br (X i) A = 0 := by
  rw [br_Z_eq_zero, br_X_eq_zero]
  rfl

theorem Quiet.brZ (h : Quiet i A) : br (Z i) A = 0 := (quiet_iff.mp h).1
theorem Quiet.brX (h : Quiet i A) : br (X i) A = 0 := (quiet_iff.mp h).2

theorem br_zero (A : Op ι) : br A 0 = 0 := by simp [br]

theorem br_mul (P A C : Op ι) : br P (A * C) = br P A * C + A * br P C := by
  simp only [br, mul_sub, sub_mul, mul_assoc]
  abel

theorem Quiet.mul (hA : Quiet i A) (hC : Quiet i C) : Quiet i (A * C) := by
  rw [quiet_iff, br_mul, br_mul, hA.brZ, hC.brZ, hA.brX, hC.brX]
  simp

theorem Quiet.bracket (hA : Quiet i A) (hC : Quiet i C) : Quiet i (br A C) :=
  (hA.mul hC).sub (hC.mul hA)

theorem quiet_Z (hne : i ≠ j) : Quiet i (Z j) := by
  constructor
  · intro x y h
    exact Matrix.diagonal_apply_ne _ (fun e => h (congrFun e i))
  intro x y
  by_cases e : x = y
  · subst y
    simp [Z, hne.symm]
  have hf : flip i x ≠ flip i y := fun eq => e (by
    simpa only [flip_flip] using congrArg (flip i) eq)
  simp [Z, Matrix.diagonal_apply_ne _ hf, Matrix.diagonal_apply_ne _ e]

theorem quiet_X (hne : i ≠ j) : Quiet i (X j) := by
  constructor
  · intro x y h
    have hne' : flip j x ≠ y := fun e => h (by
      simpa [hne] using congrFun e i)
    simp [X, hne']
  intro x y
  have hinj : Function.Injective (flip i) :=
    Function.Involutive.injective (flip_flip i)
  simp only [X, Matrix.of_apply, flip_comm j i x, hinj.eq_iff]

/-- Disjoint single-site tests can be applied in either order. -/
theorem br_swap {P T : Op ι} (h : br P T = 0) (A : Op ι) :
    br P (br T A) = br T (br P A) := by
  have he : P * T = T * P := sub_eq_zero.mp h
  simp only [br, mul_sub, sub_mul, mul_assoc]
  rw [← mul_assoc P T, he, mul_assoc]
  abel

private theorem diagonal_constant (h : ∀ i, Quiet i A) (x y : Cfg ι) :
    A x x = A y y := by
  suffices ∀ s : Finset ι, ∀ z : Cfg ι, (∀ i, i ∉ s → z i = y i) → A z z = A y y from
    this Finset.univ x (fun _ hi => False.elim (hi (Finset.mem_univ _)))
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro z hz
    rw [show z = y from funext fun i => hz i (Finset.notMem_empty _)]
  | @insert i s _ ih =>
    intro z hz
    by_cases e : z i = y i
    · apply ih z
      intro j hj
      by_cases he : j = i
      · exact he ▸ e
      · exact hz j (by simp [he, hj])
    rw [← (h i).2 z z]
    apply ih
    intro j hj
    by_cases he : j = i
    · subst j
      rw [flip_self]
      revert e
      cases z i <;> cases y i <;> simp
    rw [flip_other he, hz j (by simp [he, hj])]

theorem scalar_of_quiet (h : ∀ i, Quiet i A) : ∃ c : ℂ, A = c • (1 : Op ι) := by
  let z : Cfg ι := fun _ => false
  refine ⟨A z z, ?_⟩
  ext x y
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases he : x = y
  · subst y
    simpa using diagonal_constant h x z
  obtain ⟨i, hi⟩ := Function.ne_iff.mp he
  rw [ite_eq_right he, mul_zero, (h i).1 x y hi]

end StressTensor.IsingIII.Conservation

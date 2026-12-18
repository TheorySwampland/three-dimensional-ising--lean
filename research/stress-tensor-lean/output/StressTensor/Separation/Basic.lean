module

public import QFTInfra.Foundation.Spacetime
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Orbit pairings for two perpendicular coordinate reflections. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open QFTInfra.Foundation

/-- The two low bits record which of the two mirrors act. -/
def op (g a : Fin 4) : Fin 4 := g ^^^ a

/-- The element 1 negates the first coordinate, 2 the second. -/
def act (g : Fin 4) (x : Point 2) : Point 2 := fun i =>
  if (i = 0 ∧ (g = 1 ∨ g = 3)) ∨ (i = 1 ∧ (g = 2 ∨ g = 3)) then -x i else x i

@[simp] theorem op_zero : ∀ g, op g 0 = g := by decide
@[simp] theorem zero_op : ∀ g, op 0 g = g := by decide
@[simp] theorem op_self : ∀ g, op g g = 0 := by decide
theorem op_comm : ∀ g h, op g h = op h g := by decide
theorem op_assoc : ∀ g h k, op (op g h) k = op g (op h k) := by decide
@[simp] theorem op_cancel (g h) : op (op g h) h = g := by rw [op_assoc, op_self, op_zero]

/-- Multiplication by a group element permutes the four labels. -/
def shift (a : Fin 4) : Equiv.Perm (Fin 4) where
  toFun g := op g a
  invFun g := op g a
  left_inv g := op_cancel g a
  right_inv g := op_cancel g a

@[simp] theorem shift_apply (a g : Fin 4) : shift a g = op g a := rfl
@[simp] theorem act_zero (x : Point 2) : act 0 x = x := by
  ext i
  simp [act]

theorem act_op (g a : Fin 4) (x : Point 2) : act (op g a) x = act g (act a x) := by
  funext i
  fin_cases g <;> fin_cases a <;> fin_cases i <;> norm_num [act, op]

@[simp] theorem act_twice (g : Fin 4) (x : Point 2) : act g (act g x) = x := by
  rw [← act_op, op_self, act_zero]

theorem act_injective (g : Fin 4) : Function.Injective (act g) :=
  Function.LeftInverse.injective (act_twice g)

theorem act_add (g : Fin 4) (x y : Point 2) : act g (x + y) = act g x + act g y := by
  ext i
  simp only [act, Pi.add_apply]
  split <;> ring

theorem act_smul (g : Fin 4) (c : ℝ) (x : Point 2) : act g (c • x) = c • act g x := by
  ext i
  simp only [act, Pi.smul_apply, smul_eq_mul]
  split <;> ring

theorem act_abs (g : Fin 4) (x : Point 2) (i : Fin 3) : |act g x i| = |x i| := by
  unfold act
  split <;> simp

abbrev MatrixElement := List (Point 2) → ℝ
abbrev Pairing := List (Fin 4 × Point 2 × Point 2)

/-- Insertion of one C. The remaining labels may be present as spectators. -/
def C (E : MatrixElement) (a : Fin 4) (x y : Point 2) : MatrixElement :=
  fun w => ∑ g : Fin 4, E (act g x :: act (op g a) y :: w)

/-- A same-orbit insertion, safe away from the mirrors when a ≠ 0. -/
def B (E : MatrixElement) (a : Fin 4) (x : Point 2) : MatrixElement := C E a x x

/-- Matrix element of any finite list of separated pairings. -/
def matrix (E : MatrixElement) : Pairing → ℝ
  | [] => E []
  | (a, x, y) :: p => matrix (C E a x y) p

@[simp] theorem matrix_nil (E : MatrixElement) : matrix E [] = E [] := rfl

theorem matrix_cons (E : MatrixElement) (a : Fin 4) (x y : Point 2) (p : Pairing) :
    matrix E ((a, x, y) :: p) = matrix (C E a x y) p := by
  rfl

/-- Symmetry of the separated magnetic slots, with external states held fixed. -/
def Symmetric (E : MatrixElement) : Prop := ∀ {u v}, List.Perm u v → E u = E v

/-- Positive chamber for the two mirrors. -/
def Chamber (x : Point 2) : Prop := 0 < x 0 ∧ 0 < x 1

/-- Two independent centers with pairwise disjoint mirror orbits. -/
def Apart (x y : Point 2) : Prop := ∀ g a, act g x ≠ act a y

end StressTensor.Separation
end

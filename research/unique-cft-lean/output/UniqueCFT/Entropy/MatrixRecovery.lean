module

public import UniqueCFT.Entropy.MatrixCutoff
public import UniqueCFT.Entropy.MatrixDiagonal

/-!
# Matrix approximants on varying real Hilbert spaces

Both one-copy and two-copy spin trials are contractive representations
of real matrix algebras. The same formulas for products, adjoints and
the rational cutoff work in either representation.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open ContinuousLinearMap
open scoped Matrix Matrix.Norms.L2Operator

structure MatrixRepresentation (U H : Type*) [Fintype U] [DecidableEq U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] where
  action : Matrix U U ℝ → H →L[ℝ] H
  add : ∀ X Y, action (X + Y) = action X + action Y
  mul : ∀ X Y, action (X * Y) = (action X).comp (action Y)
  smul : ∀ (c : ℝ) X, action (c • X) = c • action X
  transpose : ∀ X, action Xᵀ = adjoint (action X)
  bound : ∀ X, ‖action X‖ ≤ ‖X‖

def fiberRepresentation (W U : Type*) [Fintype W] [Fintype U] [DecidableEq U] :
    MatrixRepresentation U (FiberSpace W U) where
  action := Fiber.act W
  add := Fiber.act_add W
  mul := Fiber.act_mul W
  smul := Fiber.act_smul W
  transpose := Fiber.act_transpose W
  bound := Fiber.act_norm_le W

variable {H U : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℝ (H n)]
    [∀ n, CompleteSpace (H n)] [∀ n, Fintype (U n)] [∀ n, DecidableEq (U n)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Strong approximation simultaneously on actions and adjoints. -/
structure MatrixApproximation (R : ∀ n, MatrixRepresentation (U n) (H n))
    (J : ∀ n, E →L[ℝ] H n) (X : ∀ n, Matrix (U n) (U n) ℝ) (x : E →L[ℝ] E) : Prop where
  strong : StrongAction (StrongApproximation J) (fun n => (R n).action (X n)) x
  strongAdjoint : StrongAction (StrongApproximation J)
    (fun n => adjoint ((R n).action (X n))) (adjoint x)

namespace MatrixApproximation

variable {R : ∀ n, MatrixRepresentation (U n) (H n)} {J : ∀ n, E →L[ℝ] H n}
    {X Y : ∀ n, Matrix (U n) (U n) ℝ} {x y : E →L[ℝ] E}

theorem comp (hx : MatrixApproximation R J X x) (hy : MatrixApproximation R J Y y) :
    MatrixApproximation R J (fun n => X n * Y n) (x.comp y) := by
  constructor
  · simp only [MatrixRepresentation.mul]
    exact hx.strong.comp hy.strong
  · simp only [MatrixRepresentation.mul, adjoint_comp]
    exact hy.strongAdjoint.comp hx.strongAdjoint

theorem transpose (hx : MatrixApproximation R J X x) :
    MatrixApproximation R J (fun n => (X n)ᵀ) (adjoint x) := by
  constructor
  · simp only [MatrixRepresentation.transpose]
    exact hx.strongAdjoint
  · simp only [MatrixRepresentation.transpose, adjoint_adjoint]
    exact hx.strong

theorem add (hx : MatrixApproximation R J X x) (hy : MatrixApproximation R J Y y) :
    MatrixApproximation R J (fun n => X n + Y n) (x + y) := by
  constructor
  · simp only [MatrixRepresentation.add]
    exact hx.strong.add hy.strong
  · simp only [MatrixRepresentation.add, map_add]
    exact hx.strongAdjoint.add hy.strongAdjoint

theorem smul (hx : MatrixApproximation R J X x) (c : ℝ) :
    MatrixApproximation R J (fun n => c • X n) (c • x) := by
  constructor
  · simp only [MatrixRepresentation.smul]
    exact hx.strong.smul c
  · simp only [MatrixRepresentation.smul, map_smulₛₗ, starRingEnd_apply, star_trivial]
    exact hx.strongAdjoint.smul c

/-- Only positive powers are required, so the representation may be nonunital. -/
theorem pow_succ (hx : MatrixApproximation R J X x) (k : ℕ) :
    MatrixApproximation R J (fun n => (X n) ^ (k+1)) (x ^ (k+1)) := by
  induction k with
  | zero => simpa only [Nat.zero_add, pow_one] using hx
  | succ k ih =>
    simp only [_root_.pow_succ _ (k + 1)]
    exact ih.comp hx

end MatrixApproximation
end UniqueCFT.Entropy.Kosaki
end

module

public import UniqueCFT.Entropy.MatrixExterior
public import UniqueCFT.Lattice.Strip.Window.Conditional

/-!
# Moving a classical register to the exterior chart

The same measured register is visible to an interior trial and to the
exterior update. We regroup the finite counting basis so that the
exterior conditional law may depend on that register without changing it.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Update

open Entropy Kosaki Kosaki.Fiber Matrix

variable {A B W U S L I R : Type*} [Fintype A] [Fintype B]
    {T : A → B → ℝ} {v : FiberSpace W U} (k : U ≃ S × L) (C : VacuumChart T v)

def moveLabel : ((W × L) × S) ≃ (W × U) where
  toFun x := (x.1.1, k.symm (x.2, x.1.2))
  invFun y := ((y.1, (k y.2).2), (k y.2).1)
  left_inv x := by simp
  right_inv y := by simp

def labelVacuum (k : U ≃ S × L) (v : FiberSpace W U) : FiberSpace (W × L) S :=
  vector fun w s => v w.1 (k.symm (s, w.2))

/-- The original probability law and vacuum, with the measured register
moved from the interior alphabet to the exterior one. -/
def labelChart : VacuumChart T (labelVacuum k v) where
  e := (moveLabel k).trans C.e
  nonzero _ _ := C.nonzero _ _
  mass _ _ := C.mass _ _

theorem labelChart_symm (a : A) (b : B) :
    (labelChart k C).e.symm (a,b) =
      (((C.e.symm (a,b)).1, (k (C.e.symm (a,b)).2).2), (k (C.e.symm (a,b)).2).1) := rfl

/-- The update index is unchanged. The retained index also stores the
interior spin record. -/
def retainLabel (e : W ≃ I × R) (L : Type*) : (W × L) ≃ I × (R × L) :=
  (Equiv.prodCongr e (Equiv.refl L)).trans (Equiv.prodAssoc _ _ _)

variable [Fintype W] [Fintype U] [Fintype L] [DecidableEq L]

/-- Scalar readings of a family of label-dependent spectator matrices
are exactly the readings in the regrouped chart of its block sum. -/
theorem read_exterior (Y : L → Matrix W W ℝ) (Z : Matrix (W × L) (W × L) ℝ)
    (hZ : ∀ w z l m, Z (w,l) (z,m) = if m = l then Y l w z else 0)
    (u : FiberSpace W U) :
    C.read (exterior (fun i => (k i).2) Y u) =
      scalar (labelChart k C) Z (C.read u) := by
  funext a b
  rw [scalar, labelChart_symm]
  dsimp only
  rw [Fintype.sum_prod_type]
  simp only [hZ, ite_mul, zero_mul, Fintype.sum_ite_eq', VacuumChart.read,
    labelVacuum, vector, PiLp.toLp_apply, Prod.mk.eta, Equiv.symm_apply_apply,
    labelChart, Equiv.trans_apply, moveLabel, Equiv.coe_fn_mk, exterior_apply]
  simp only [div_mul_cancel₀ _ (C.nonzero _ _)]

variable [DecidableEq W]

/-- Multiplication on the whole spectator register including the measured spins. -/
theorem read_exterior_multiply (g : W × L → ℝ) (u : FiberSpace W U) :
    C.read (exterior (fun i => (k i).2) (fun l => diagonal (fun w => g (w,l))) u) =
      scalar (labelChart k C) (diagonal g) (C.read u) := by
  apply read_exterior
  intro w z l m
  by_cases h : m = l
  · subst m
    simp [diagonal_apply]
  · simp [h, Ne.symm h]

variable [Fintype I] [Fintype R] [DecidableEq R] (e : W ≃ I × R) (p : R × L → I → ℝ)

/-- An actual label-dependent exterior update, with the register unchanged. -/
def labelConditional (l : L) : Generator W := conditional e (fun r => p (r,l))

theorem read_exterior_conditional (hp : ∀ d i, 0 ≤ p d i) (hs : ∀ d, ∑ i, p d i = 1)
    (u : FiberSpace W U) :
    C.read (exterior (fun i => (k i).2) (fun l => (labelConditional e p l).matrix) u) =
      scalar (labelChart k C) (conditional (retainLabel e L) p).matrix (C.read u) := by
  apply read_exterior
  intro w z l m
  rw [matrix_apply _ _ hp hs, labelConditional,
    matrix_apply _ _ (fun r => hp (r,l)) (fun r => hs (r,l))]
  by_cases h : m = l
  · subst m
    simp [retainLabel, root]
  · simp [retainLabel, h]

end UniqueCFT.StripWindow.Update
end

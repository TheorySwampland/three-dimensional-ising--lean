module

public import UniqueCFT.Lattice.Strip.Window.Update
public import UniqueCFT.Entropy.Kosaki.Draw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! On the scalar sample space, a counting-basis update carries two
square-root density corrections. They cancel for multiplication.
Retaining them for the update makes the commutation exact even when
the exterior spins are correlated with the interior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki Kosaki.Fiber Matrix
open scoped Matrix.Norms.L2Operator

namespace Update

variable {A B W U D : Type*} [Fintype A] [Fintype B]
    {T : A → B → ℝ} {v : FiberSpace W U} (C : VacuumChart T v)

/-- Counting vector of a function of the two full records. -/
def encode (f : A → B → ℝ) : FiberSpace W U :=
  vector fun w u => f (C.e (w, u)).1 (C.e (w, u)).2 * v w u

@[simp] theorem read_encode (f : A → B → ℝ) : C.read (encode C f) = f := by
  funext a b
  simp only [VacuumChart.read, encode, vector, PiLp.toLp_apply, Prod.mk.eta,
    Equiv.apply_symm_apply]
  exact mul_div_cancel_right₀ _ (C.nonzero _ _)

variable [Fintype W] [DecidableEq W]

/-- Explicit scalar action after the vacuum change of measure. -/
def scalar (Y : Matrix W W ℝ) (f : A → B → ℝ) (a : A) (b : B) :=
  let wu := C.e.symm (a, b)
  (∑ z, Y wu.1 z * (f (C.e (z, wu.2)).1 (C.e (z, wu.2)).2 * v z wu.2)) / v wu.1 wu.2

theorem read_act [Fintype U] (Y : Matrix W W ℝ) (f : A → B → ℝ) :
    C.read (actExterior U Y (encode C f)) = scalar C Y f := rfl

theorem scalar_diagonal (g : W → ℝ) (f : A → B → ℝ) (a : A) (b : B) :
    scalar C (diagonal g) f a b = g (C.e.symm (a, b)).1 * f a b := by
  simp only [scalar, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Prod.mk.eta, Equiv.apply_symm_apply]
  rw [← mul_assoc, mul_div_cancel_right₀ _ (C.nonzero _ _)]

variable [DecidableEq D] (label : W → D) (g : W → ℝ)

/-- The reference conditional mass on a single retained sector. -/
def probability (w z : W) : ℝ :=
  if label z = label w then g z ^ 2 / mass label g (label w) else 0

omit [DecidableEq W] in
theorem sum_probability (hg : ∀ z, g z ≠ 0) (w : W) :
    ∑ z, probability label g w z = 1 := by
  have he : ∑ z, probability label g w z =
      mass label g (label w) / mass label g (label w) := by
    simp only [probability, mass, Finset.sum_div, ite_div, zero_div]
  rw [he, div_self (mass_pos label g hg w).ne']

omit [DecidableEq W] in
theorem scalar_projection (hg : ∀ z, g z ≠ 0) (f : A → B → ℝ) (a : A) (b : B) :
    scalar C (projection label g) f a b =
      let wu := C.e.symm (a, b)
      g wu.1 / v wu.1 wu.2 * ∑ z, probability label g wu.1 z *
        (v z wu.2 / g z) * f (C.e (z, wu.2)).1 (C.e (z, wu.2)).2 := by
  simp only [scalar, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [projection, Matrix.of_apply, probability]
  split
  · have hz := hg z
    field_simp
  · ring

end Update

end UniqueCFT.StripWindow
end

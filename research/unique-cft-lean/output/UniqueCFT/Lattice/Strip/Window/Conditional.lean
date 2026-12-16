module

public import UniqueCFT.Lattice.Strip.Window.Generator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! An exterior update specified by the conditional probabilities of
the replaced coordinates given a local reference record. The formula
on functions is a finite conditional sum with its density correction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki

namespace Update

variable {W I D : Type*} [Fintype W] [Fintype I] [Fintype D]
    [DecidableEq D] (e : W ≃ I × D) (p : D → I → ℝ)

def root (w : W) : ℝ := Real.sqrt (p (e w).2 (e w).1)

theorem mass_eq_one (hp : ∀ d i, 0 ≤ p d i) (hs : ∀ d, ∑ i, p d i = 1) (d : D) :
    mass (fun w => (e w).2) (root e p) d = 1 := by
  rw [mass, ← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [root, Equiv.apply_symm_apply, Real.sq_sqrt (hp _ _),
    Fintype.sum_ite_eq', hs]

/-- All coordinates outside the replaced block are retained. -/
def conditional [DecidableEq W] : Generator W :=
  Generator.resample (fun w => (e w).2) (root e p)

theorem matrix_apply [DecidableEq W] (hp : ∀ d i, 0 ≤ p d i)
    (hs : ∀ d, ∑ i, p d i = 1) (w z : W) :
    (conditional e p).matrix w z =
      if (e z).2 = (e w).2 then root e p w * root e p z else 0 := by
  simp only [conditional, Generator.resample, projection, Matrix.of_apply, mass_eq_one e p hp hs,
    div_one]

variable {A B U : Type*} [Fintype A] [Fintype B]
    {T : A → B → ℝ} {v : FiberSpace W U} (C : VacuumChart T v)

/-- The conditional mass ratio is taken with the full vacuum amplitudes
on the fixed exterior sector. The normalizing factor cancels. -/
theorem scalar_conditional [DecidableEq W] (hp : ∀ d i, 0 < p d i)
    (hs : ∀ d, ∑ i, p d i = 1) (f : A → B → ℝ) (a : A) (b : B) :
    scalar C (conditional e p).matrix f a b =
      let wu := C.e.symm (a, b)
      let d := (e wu.1).2
      (root e p wu.1 / v wu.1 wu.2) * ∑ i,
        let z := e.symm (i, d)
        p d i * (v z wu.2 / root e p z) * f (C.e (z, wu.2)).1 (C.e (z, wu.2)).2 := by
  have hg (w) : root e p w ≠ 0 := (Real.sqrt_pos.mpr (hp _ _)).ne'
  rw [show (conditional e p).matrix = projection (fun w => (e w).2) (root e p) from rfl,
    scalar_projection _ _ _ hg]
  dsimp only
  congr 1
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [probability, root, Equiv.apply_symm_apply, Real.sq_sqrt (hp _ _).le,
    mass_eq_one e p (fun d i => (hp d i).le) hs, div_one, ite_mul, zero_mul,
    Fintype.sum_ite_eq']

end Update

end UniqueCFT.StripWindow
end

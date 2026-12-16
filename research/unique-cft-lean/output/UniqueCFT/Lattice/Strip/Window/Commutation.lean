module

public import UniqueCFT.Lattice.Strip.Window.Conditional
import Mathlib.Tactic.Ring

/-! A finite update changes one coordinate with the others fixed.
Two such updates commute if the replacements commute and neither
reads any coordinate changed by the other. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki Matrix
open scoped Matrix

namespace Update

variable {W I R J S : Type*} (e : W ≃ I × R) (p : R → I → ℝ)
    (f : W ≃ J × S) (q : S → J → ℝ)

/-- Replace the indicated coordinate and retain all other data. -/
def replace (w : W) (i : I) := e.symm (i, (e w).2)

/-- One row of the rank-one update, in the basis of replacements. -/
def coefficient (w : W) (i : I) :=
  Real.sqrt (p (e w).2 (e w).1) * Real.sqrt (p (e w).2 i)

/-- Neither the current coordinate nor its reference law sees the
replacement in the other block. -/
def Stable : Prop :=
  ∀ w j, (e (replace f w j)).1 = (e w).1 ∧ p (e (replace f w j)).2 = p (e w).2

theorem Stable.coeff (h : Stable e p f) (w : W) (i : I) (j : J) :
    coefficient e p (replace f w j) i = coefficient e p w i := by
  rw [coefficient, (h w j).1, (h w j).2, coefficient]

variable [Fintype W] [DecidableEq W] [Fintype I] [Fintype R] [DecidableEq R]

theorem conditional_mulVec (hp : ∀ d i, 0 ≤ p d i) (hs : ∀ d, ∑ i, p d i = 1)
    (x : W → ℝ) (w : W) :
    ((conditional e p).matrix *ᵥ x) w =
      ∑ i, coefficient e p w i * x (replace e w i) := by
  rw [mulVec, dotProduct, ← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [matrix_apply e p hp hs, Equiv.apply_symm_apply, root, ite_mul, zero_mul,
    Fintype.sum_ite_eq', coefficient, replace]

theorem conditional_diagonal (hp : ∀ d i, 0 ≤ p d i) (hs : ∀ d, ∑ i, p d i = 1)
    (g : W → ℝ) (hg : ∀ w i, g (replace e w i) = g w) :
    Commute (conditional e p).matrix (diagonal g) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  funext w
  rw [← mulVec_mulVec, ← mulVec_mulVec, conditional_mulVec e p hp hs,
    mulVec_diagonal, conditional_mulVec e p hp hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal, hg]
  ring

variable [Fintype J] [Fintype S] [DecidableEq S]

theorem conditional_commute (hp : ∀ d i, 0 ≤ p d i) (hs : ∀ d, ∑ i, p d i = 1)
    (hq : ∀ d j, 0 ≤ q d j) (ht : ∀ d, ∑ j, q d j = 1)
    (he : Stable e p f) (hf : Stable f q e)
    (hr : ∀ w i j, replace f (replace e w i) j = replace e (replace f w j) i) :
    Commute (conditional e p).matrix (conditional f q).matrix := by
  apply Matrix.ext_of_mulVec_single
  intro k
  funext w
  rw [← mulVec_mulVec, ← mulVec_mulVec, conditional_mulVec e p hp hs,
    conditional_mulVec f q hq ht]
  simp only [conditional_mulVec e p hp hs, conditional_mulVec f q hq ht, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Stable.coeff e p f he, Stable.coeff f q e hf, hr]
  ring

end Update

end UniqueCFT.StripWindow
end

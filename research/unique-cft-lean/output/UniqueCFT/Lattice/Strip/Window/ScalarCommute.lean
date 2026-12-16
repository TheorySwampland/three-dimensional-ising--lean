module

public import UniqueCFT.Lattice.Strip.Window.Local
import Mathlib.Tactic.Ring

/-! Multiplication of counting matrices agrees exactly with composition
after passing to scalar observations in one vacuum chart. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D

namespace Update

variable {A B W U : Type*} [Fintype A] [Fintype B] [Fintype W]
    {T : A → B → ℝ} {v : FiberSpace W U} (C : VacuumChart T v)

theorem scalar_mul (X Y : Matrix W W ℝ) (f : A → B → ℝ) :
    scalar C (X * Y) f = scalar C X (scalar C Y f) := by
  funext a b
  simp only [scalar, Prod.mk.eta, Equiv.symm_apply_apply,
    div_mul_cancel₀ _ (C.nonzero _ _), Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem scalar_commute {X Y : Matrix W W ℝ} (h : Commute X Y) (f : A → B → ℝ) :
    scalar C X (scalar C Y f) = scalar C Y (scalar C X f) := by
  rw [← scalar_mul, ← scalar_mul, h.eq]

end Update

namespace Patch

variable {A B U : Type*} [Fintype A] [Fintype B]
    {T : A → B → ℝ} {V : Finset PlaneSite} {v : FiberSpace (Pattern V) U}
    (C : VacuumChart T v) (s t : Patch V) (ν : CriticalState)

theorem scalar_commute (hd : Disjoint s.support t.support) (f : A → B → ℝ) :
    Update.scalar C (s.generator ν).matrix (Update.scalar C (t.generator ν).matrix f) =
      Update.scalar C (t.generator ν).matrix (Update.scalar C (s.generator ν).matrix f) :=
  Update.scalar_commute C (s.commute t ν hd) f

theorem scalar_multiply {D : Finset PlaneSite} (h : D ⊆ V) (hd : Disjoint D s.sites)
    (g : Pattern D → ℝ) (f : A → B → ℝ) :
    let m := fun a b => g (Mutual.subsetSplit h (C.e.symm (a, b)).1).1
    Update.scalar C (s.generator ν).matrix (fun a b => m a b * f a b) =
      fun a b => m a b * Update.scalar C (s.generator ν).matrix f a b := by
  have he := Update.scalar_commute C (s.commute_diagonal ν h hd g) f
  simp only [show ∀ k F, Update.scalar C (Matrix.diagonal k) F =
    fun a b => k (C.e.symm (a, b)).1 * F a b from
      fun _ _ => funext fun _ => funext fun _ => Update.scalar_diagonal _ _ _ _ _] at he
  exact he

end Patch

end UniqueCFT.StripWindow
end

module

public import UniqueCFT.Lattice.Strip.Window.Conditional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Retained-sector coordinates for a local update. Reindexing the
finite product draw by its retained record and replaced sites gives
the actual block masses, including the untouched interior spins. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki Transfer

namespace Update

variable {A B W U I R : Type*} [Fintype A] [Fintype B] {T : A → B → ℝ} {v : FiberSpace W U}
    (e : W ≃ I × R) (C : VacuumChart T v)

/-- Retained exterior sites together with the two untouched interiors. -/
def retained (a : A) (b : B) : R × U :=
  let wu := C.e.symm (a, b)
  ((e wu.1).2, wu.2)

def block : ((R × U) × I) ≃ A × B where
  toFun x := C.e (e.symm (x.2, x.1.1), x.1.2)
  invFun x := (retained e C x.1 x.2, (e (C.e.symm x).1).1)
  left_inv := by
    intro x
    simp [retained]
  right_inv := by
    intro x
    simp [retained]

theorem retained_block (d : R × U) (i : I) :
    retained e C (block e C (d, i)).1 (block e C (d, i)).2 = d :=
  congrArg Prod.fst ((block e C).symm_apply_apply (d, i))

/-- The unconditioned amplitude in an actual block. -/
def amplitude (v : FiberSpace W U) (d : R × U) (i : I) : ℝ :=
  v (e.symm (i, d.1)) d.2

variable [Fintype I]

def scale (v : FiberSpace W U) (d : R × U) : ℝ :=
  Real.sqrt (∑ i, amplitude e v d i ^ 2)

theorem scale_sq (d : R × U) : scale e v d ^ 2 = ∑ i, amplitude e v d i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem scale_pos (d : R × U) (i : I) (hv : ∀ w u, v w u ≠ 0) : 0 < scale e v d := by
  apply Real.sqrt_pos.mpr
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero (hv _ _)⟩

variable [Fintype U] [Fintype R] {α : Type*} [MeasurableSpace α] {μ : Measure α} (D : Draw μ T)

/-- Integration in block coordinates uses the true vacuum mass. -/
theorem block_integral (F : A → B → ℝ) :
    (∫ ω, F (D.left ω) (D.right ω) ∂μ) = ∑ d, ∑ i,
      amplitude e v d i ^ 2 * F (block e C (d, i)).1 (block e C (d, i)).2 := by
  calc
    _ = ∑ p : A × B, row T p.1 * col T p.2 * F p.1 p.2 := by
      rw [D.integral F, Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      ring
    _ = _ := by
      rw [← (block e C).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ => ?_
      exact congrArg (· * F (block e C (d, i)).1 (block e C (d, i)).2)
        (C.mass (e.symm (i, d.1)) d.2)

end Update

end UniqueCFT.StripWindow
end

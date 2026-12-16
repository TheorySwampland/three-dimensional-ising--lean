module

public import UniqueCFT.Lattice.Strip.Window.Sector
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Square-root Radon–Nikodym factors for local resampling.

The reference probability is conditioned only on the chosen ring.
The denominator is the actual conditional probability given the full
retained record. Both appearances of the correction use the same
original probability space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki Transfer

namespace Update

variable {A B W U I R : Type*} [Fintype A] [Fintype B] [Fintype I]
    {T : A → B → ℝ} {v : FiberSpace W U} (e : W ≃ I × R) (p : R → I → ℝ)
    (C : VacuumChart T v)

/-- Reference amplitude divided by the true conditional amplitude. -/
def correction (a : A) (b : B) : ℝ :=
  let wu := C.e.symm (a, b)
  root e p wu.1 * scale e v (retained e C a b) / v wu.1 wu.2

theorem correction_block (d : R × U) (i : I) :
    correction e p C (block e C (d, i)).1 (block e C (d, i)).2 =
      root e p (e.symm (i, d.1)) * scale e v d / amplitude e v d i := by
  simp [correction, block, amplitude, retained]

theorem correction_sq (hp : ∀ d i, 0 ≤ p d i) (d : R × U) (i : I) :
    correction e p C (block e C (d, i)).1 (block e C (d, i)).2 ^ 2 =
      p d.1 i * (∑ j, amplitude e v d j ^ 2) / amplitude e v d i ^ 2 := by
  rw [correction_block, div_pow, mul_pow, scale_sq]
  simp only [root, Equiv.apply_symm_apply, Real.sq_sqrt (hp _ _)]

/-- The numerator of the conditional mean of the corrected input. -/
def moment (f : A → B → ℝ) (d : R × U) : ℝ := ∑ i,
  root e p (e.symm (i, d.1)) * amplitude e v d i *
    f (block e C (d, i)).1 (block e C (d, i)).2

def prediction (f : A → B → ℝ) (d : R × U) : ℝ :=
  moment e p C f d / scale e v d

theorem scalar_eq_correction [Fintype W] [Fintype R] [DecidableEq W] [DecidableEq R]
    (hp : ∀ d i, 0 ≤ p d i) (hs : ∀ d, ∑ i, p d i = 1) (f : A → B → ℝ) (a : A) (b : B) :
    scalar C (conditional e p).matrix f a b =
      correction e p C a b * prediction e p C f (retained e C a b) := by
  let x := C.e.symm (a, b)
  have hu := (scale_pos e (retained e C a b) (e x.1).1 C.nonzero).ne'
  have hm : scalar C (conditional e p).matrix f a b =
      root e p x.1 * moment e p C f (retained e C a b) / v x.1 x.2 := by
    unfold scalar
    dsimp only
    congr 1
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, moment, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [matrix_apply e p hp hs, Equiv.apply_symm_apply, ite_mul, zero_mul,
      Fintype.sum_ite_eq']
    simp only [block, amplitude, retained, Equiv.coe_fn_mk, x]
    ring
  rw [hm, correction, prediction]
  dsimp only
  unfold x
  field_simp

variable [Fintype U] [Fintype R] [Nonempty I]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (D : Draw μ T)

theorem prediction_pair (f : A → B → ℝ) (g : R × U → ℝ) :
    (∫ ω, (correction e p C (D.left ω) (D.right ω) * f (D.left ω) (D.right ω)) *
        g (retained e C (D.left ω) (D.right ω)) ∂μ) =
      ∫ ω, prediction e p C f (retained e C (D.left ω) (D.right ω)) *
        g (retained e C (D.left ω) (D.right ω)) ∂μ := by
  rw [block_integral e C D (fun a b => (correction e p C a b * f a b) * g (retained e C a b)),
    block_integral e C D (fun a b => prediction e p C f (retained e C a b) *
      g (retained e C a b))]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [retained_block, correction_block]
  rw [← Finset.sum_mul, ← scale_sq]
  calc
    _ = moment e p C f d * (scale e v d * g d) := by
      rw [moment, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have ha : amplitude e v d i ≠ 0 := C.nonzero _ _
      field_simp
    _ = _ := by
      rw [prediction]
      have hu := (scale_pos e d (Classical.arbitrary I) C.nonzero).ne'
      field_simp

end Update

end UniqueCFT.StripWindow
end

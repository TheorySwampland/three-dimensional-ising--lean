module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import StressTensor.IsingIII.Conservation.Definition
import Mathlib.Algebra.BigOperators.Fin

/-! # Ordered products and periodic matrix paths -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation

variable {N : ℕ}

section Product

variable {M : Type} [Monoid M]

/-- Ordered product of `k` successive factors starting at `t`. -/
def chain (A : ZMod N → M) (t : ZMod N) : ℕ → M
  | 0 => 1
  | k + 1 => A t * chain A (t + 1) k

@[simp] theorem chain_zero (A : ZMod N → M) (t : ZMod N) :
    chain A t 0 = 1 := rfl

theorem chain_succ (A : ZMod N → M) (t : ZMod N) (k : ℕ) :
    chain A t (k + 1) = A t * chain A (t + 1) k := rfl

theorem chain_add (A : ZMod N → M) (t : ZMod N) (k l : ℕ) :
    chain A t (k + l) = chain A t k * chain A (t + k) l := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, chain_succ, ih, chain_succ, mul_assoc, Nat.cast_succ,
      add_right_comm t 1, add_assoc]

end Product

variable {I : Type}

/-- A path of length `k` stores its initial `k` vertices separately
from its terminal vertex. -/
private def weight {k : ℕ} (A : ZMod N → Matrix I I ℂ) (t : ZMod N)
    (x : Fin k → I) (j : I) : ℂ :=
  ∏ s : Fin k, A (t + s.val) (x s) (Fin.snoc (α := fun _ => I) x j s.succ)

private theorem weight_cons {k : ℕ} (A : ZMod N → Matrix I I ℂ) (t : ZMod N)
    (i : I) (x : Fin (k + 1) → I) (j : I) :
    weight A t (Fin.cons i x) j = A t i (x 0) * weight A (t + 1) x j := by
  rw [weight, Fin.prod_univ_succ, weight, ← Fin.cons_snoc_eq_snoc_cons]
  simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.cons_zero, Fin.cons_succ,
    Fin.snoc_apply_zero, Fin.val_succ, Nat.cast_succ]
  congr 1
  exact Finset.prod_congr rfl fun s _ => by rw [← add_assoc, add_right_comm]

private theorem sum_cons [Fintype I] {k : ℕ} (f : (Fin (k + 1) → I) → ℂ) :
    ∑ x, f x = ∑ i, ∑ x : Fin k → I, f (Fin.cons i x) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) => I)) f, Fintype.sum_prod_type]
  rfl

private theorem chain_entry [Fintype I] [DecidableEq I]
    (A : ZMod N → Matrix I I ℂ) (t : ZMod N) (k : ℕ) (i j : I) :
    chain A t (k + 1) i j = ∑ x : Fin k → I, weight A t (Fin.cons i x) j := by
  induction k generalizing t i with
  | zero =>
    simp [chain_succ, weight, ← Fin.cons_snoc_eq_snoc_cons, Fin.snoc_zero]
  | succ k ih =>
    rw [chain_succ, Matrix.mul_apply, sum_cons]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ih, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [weight_cons, Fin.cons_zero]

private theorem trace_path [NeZero N] [Fintype I] [DecidableEq I]
    (A : ZMod N → Matrix I I ℂ) (t : ZMod N) :
    Matrix.trace (chain A t N) = ∑ x : Fin N → I, weight A t x (x 0) := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k =>
    rw [Matrix.trace, sum_cons]
    simp only [Matrix.diag_apply, chain_entry, Fin.cons_zero]

/-- Enumerate the cycle by offsets from an arbitrary initial site. -/
private def cycleIndex [NeZero N] (t : ZMod N) : Fin N ≃ ZMod N where
  toFun i := t + i.val
  invFun s := ⟨(s - t).val, ZMod.val_lt _⟩
  left_inv i := Fin.ext (by simp only [add_sub_cancel_left, ZMod.val_natCast_of_lt i.isLt])
  right_inv s := by simp only [ZMod.natCast_zmod_val, add_sub_cancel]

private theorem weight_cycle [NeZero N] (A : ZMod N → Matrix I I ℂ) (t : ZMod N)
    (x : ZMod N → I) :
    weight A t (x ∘ cycleIndex t) (x t) = ∏ s, A s (x s) (x (s + 1)) := by
  have hs : Fin.snoc (α := fun _ => I) (x ∘ cycleIndex t) (x t) =
      fun i : Fin (N + 1) => x (t + i.val) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last, Fin.val_last, ZMod.natCast_self, add_zero]
    · rw [Fin.snoc_castSucc, Fin.val_castSucc]
      rfl
  rw [weight, hs, ← Equiv.prod_comp (cycleIndex t) (fun s => A s (x s) (x (s + 1)))]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Fin.val_succ, Nat.cast_succ, ← add_assoc]
  rfl

/-- Taking the trace closes each path. Every periodic configuration occurs
once, independently of the site at which the product starts. -/
theorem trace_chain {N : ℕ} [NeZero N] {I : Type} [Fintype I] [DecidableEq I]
    (A : ZMod N → Matrix I I ℂ) (t : ZMod N) :
    Matrix.trace (chain A t N) = ∑ x : ZMod N → I, ∏ s, A s (x s) (x (s + 1)) := by
  rw [trace_path, ← Equiv.sum_comp ((cycleIndex t).symm.arrowCongr (Equiv.refl I))
    (fun x : Fin N → I => weight A t x (x 0))]
  refine Finset.sum_congr rfl fun x _ => ?_
  change weight A t (x ∘ cycleIndex t) (x (t + (0 : Fin N).val)) = _
  rw [Fin.val_zero, Nat.cast_zero, add_zero, weight_cycle]

end StressTensor.IsingIII.Conservation

module

public import StressTensor.IsingIII.Conservation.Contact.Push
public import StressTensor.IsingIII.Conservation.Contact.Pairing
import Mathlib.Tactic.Abel

/-! # Moving an insertion past the first layer of a cyclic product -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation.Lattice

variable {N : ℕ} {β : ℝ}

private theorem chain_congr {M : Type} [Monoid M] {A C : ZMod N → M} (t : ZMod N) (k : ℕ)
    (he : ∀ j : ℕ, j < k → A (t+j) = C (t+j)) : chain A t k = chain C t k := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    have h₀ : A t = C t := by simpa using he 0 (Nat.succ_pos _)
    rw [chain_succ, chain_succ, h₀, ih]
    intro j hj
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : ZMod N)] using
      he (j+1) (by omega)

theorem next_ne (t : ZMod N) {j : ℕ} (hj : j+1 < N) : t + 1 + j ≠ t := by
  intro he
  rw [add_assoc, add_comm (1 : ZMod N), ← Nat.cast_succ] at he
  have hz := congrArg ZMod.val (add_left_cancel (he.trans (add_zero _).symm))
  rw [ZMod.val_natCast_of_lt hj, ZMod.val_zero] at hz
  omega

/-- Multiply one layer of the external test by an additional function. -/
def attach (g : Test N) (t : ZMod N) (f : Layer N) : Test N :=
  fun s x => (if s = t then f x else 1) * g s x

theorem attach_other {s t : ZMod N} (hne : s ≠ t) (g : Test N) (f : Layer N) :
    attach g t f s = g s := by funext x; simp [attach, hne]

theorem attach_one (g : Test N) (t : ZMod N) : attach g t (fun _ => 1) = g := by
  funext s x
  simp [attach]

variable [NeZero N]

theorem factors_attach (g : Test N) (t : ZMod N) (f : Layer N) (X : Path N) :
    factors (attach g t f) X = f (X t) * factors g X := by
  simp only [factors, attach, Finset.prod_mul_distrib, Fintype.prod_ite_eq']

private theorem rotate_chain (L : Slice N β) (g : Test N) (t : ZMod N) (f : Layer N) :
    chain (L.factor (attach g t f)) (t+1) N =
      chain (L.factor g) (t+1) (N-1) * (layerDiag f * layerDiag (g t) * L.T.val) := by
  have n := NeZero.pos N
  have he : t + 1 + ↑(N-1) = t := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, ZMod.natCast_self]
    abel
  have h := chain_add (L.factor (attach g t f)) (t+1) (N-1) 1
  rw [Nat.sub_add_cancel n, he, chain_succ, chain_zero, mul_one] at h
  rw [h]
  apply congrArg₂ (· * ·)
  · apply chain_congr
    intro j hj
    rw [Slice.factor, Slice.factor, attach_other (next_ne t (by omega : j+1 < N))]
  simp only [Slice.factor, layerDiag, attach, ↓reduceIte, Complex.ofReal_mul,
    Matrix.diagonal_mul_diagonal]

theorem Slice.peel (L : Slice N β) (t : ZMod N) (g : Test N) (f : Layer N) (A : Op (Site N))
    (hc : L.push A * layerDiag (g t) = layerDiag (g t) * L.push A) :
    L.pair t g (layerDiag f * L.push A) = L.pair (t+1) (attach g t f) A := by
  have ht := chain_succ (L.factor g) t (N-1)
  rw [Nat.sub_add_cancel (NeZero.pos N)] at ht
  rw [Slice.pair, Slice.pair, ht, rotate_chain, Matrix.trace_mul_cycle' A]
  congr 1
  rw [Slice.factor]
  simp only [← mul_assoc]
  rw [mul_assoc (layerDiag f) (L.push A) (layerDiag (g t)), hc,
    ← mul_assoc (layerDiag f) (layerDiag (g t)), mul_assoc _ (L.push A) L.T.val, L.push_mul]
  simp only [mul_assoc]

theorem Slice.pair_move (L : Slice N β) (t : ZMod N) (g : Test N) (A : Op (Site N))
    (hc : L.push A * layerDiag (g t) = layerDiag (g t) * L.push A) :
    L.pair t g (L.push A) = L.pair (t+1) g A := by
  simpa only [layerDiag_one, one_mul, attach_one] using L.peel t g (fun _ => 1) A hc

end StressTensor.IsingIII.Conservation.Lattice

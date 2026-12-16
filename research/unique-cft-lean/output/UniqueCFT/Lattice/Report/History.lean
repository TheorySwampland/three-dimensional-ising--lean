module

public import UniqueCFT.Lattice.Report.Reweight
public import UniqueCFT.Lattice.Report.Microscopic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exterior information acts by a nonnegative likelihood on an arbitrary
finite set of spins. This includes hard pins, previously read letters,
and nonnegative mixtures of boundary conditions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D
open Entropy (Pattern)
open Entropy.Transfer (pair Separates row_pair col_pair)
open Mixing (CrossRatioBound)
open scoped Classical

/-- An external record with positive probability. No lower bound on a
possible observation is required. -/
structure History (B : Finset Site) where
  weight : Pattern B → ℝ
  nonneg : ∀ b, 0 ≤ weight b
  possible : ∃ b, 0 < weight b

namespace History

variable {s H B : Finset Site} {A : Type*} [Fintype A] {C : ℝ}
  (ν : CriticalState) (L : History B)

def pin (b : Pattern B) : History B where
  weight z := if z = b then 1 else 0
  nonneg _ := by split <;> simp
  possible := ⟨b, by simp⟩

def signal (s : Finset Site) : Pattern s → ℝ :=
  pull (microscopic ν B) (kernel ν s B) L.weight

theorem signal_weighted (x : Pattern s) :
    (microscopic ν s).mass x * L.signal ν s x = ∑ b, pair ν.val s B x b * L.weight b := by
  rw [signal, pull, Law.mean, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, ← mul_assoc]
  exact congrArg (· * L.weight b) (congrFun (congrFun (kernel_weighted ν s B) x) b)

theorem signal_ratio (h : CrossRatioBound (pair ν.val s B) C) (x y : Pattern s) :
    L.signal ν s x ≤ C * L.signal ν s y := by
  apply le_of_mul_le_mul_left _ (mul_pos ((microscopic ν s).positive x)
    ((microscopic ν s).positive y))
  have hm (i : Pattern s) : (microscopic ν s).mass i = ∑ b, pair ν.val s B i b :=
    (row_pair ν.val B i).symm
  calc
    _ = (microscopic ν s).mass y * ((microscopic ν s).mass x * L.signal ν s x) := by ring
    _ ≤ C * ((microscopic ν s).mass x * ((microscopic ν s).mass y * L.signal ν s y)) := by
      rw [L.signal_weighted, L.signal_weighted, hm, hm]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun b _ => ?_
      convert! mul_le_mul_of_nonneg_right (h x y z b) (L.nonneg z) using 1 <;> ring
    _ = _ := by ring

theorem signal_pos (hc : 0 < C) (h : CrossRatioBound (pair ν.val s B) C) (x : Pattern s) :
    0 < L.signal ν s x := by
  obtain ⟨b, hb⟩ := L.possible
  have h₁ : 0 < pair ν.val s B x b := by
    have hle := h.entry_lower x b
    rw [Entropy.Transfer.sum_pair, mul_one] at hle
    have hx : 0 < ∑ z, pair ν.val s B x z :=
      (pattern_positive ν x).trans_eq (row_pair ν.val B x).symm
    have hy : 0 < ∑ y, pair ν.val s B y b :=
      (pattern_positive ν b).trans_eq (col_pair ν.val s b).symm
    exact pos_of_mul_pos_right ((mul_pos hx hy).trans_le hle) hc.le
  apply pos_of_mul_pos_right _ ((microscopic ν s).positive x).le
  rw [signal_weighted]
  exact (mul_pos h₁ hb).trans_le (Finset.single_le_sum (f := fun z => pair ν.val s B x z * L.weight z)
    (fun _ _ => mul_nonneg (Entropy.Transfer.pair_nonneg _ _ _) (L.nonneg _)) (Finset.mem_univ b))

theorem signal_through (hs : Separates ν.val s H B) :
    L.signal ν s = pull (microscopic ν H) (kernel ν s H) (L.signal ν H) := by
  funext x
  apply mul_left_cancel₀ ((microscopic ν s).positive x).ne'
  rw [signal_weighted, pull, Law.mean, Finset.mul_sum]
  simp_rw [hs.markov x, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hy : Entropy.Transfer.row (pair ν.val H B) y = (microscopic ν H).mass y :=
    row_pair ν.val B y
  rw [← mul_assoc, ← mul_assoc, show (microscopic ν s).mass x * (microscopic ν H).mass y *
      kernel ν s H (x, y) = pair ν.val s H x y from
    congrFun (congrFun (kernel_weighted ν s H) x) y]
  simp_rw [hy, div_mul_eq_mul_div, mul_assoc, ← Finset.sum_div, ← Finset.mul_sum,
    ← L.signal_weighted]
  rw [← mul_assoc, mul_right_comm, mul_div_cancel_right₀ _ ((microscopic ν H).positive y).ne']

end History
end UniqueCFT.Report
end

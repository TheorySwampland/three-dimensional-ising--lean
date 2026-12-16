module

public import UniqueCFT.Lattice.SignedPivot.Factor
public import UniqueCFT.Lattice.Signed.Pattern
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Returning to the original signed pattern densities. The two
potentially small terminal factors are paid by the corresponding
marginals. The remaining cost uses one separated upper bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.SignedPivot

open Entropy Entropy.Transfer Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable (ν : CriticalState) {U V : Finset Site} (u : Pattern U) (v : Pattern V)

def marginal (u : Pattern U) := ν.val.toMeasure.real (cylinder u)

lemma positive (u : Pattern U) : 0 < marginal ν u := Report.pattern_positive ν u

def pick (u : Pattern U) (s : Bool) := if s then plusPattern U else u

lemma sign_cell (p : Pattern U → Pattern V → ℝ) (s t : Bool) :
    table p u v s t true = p (pick u s) (pick v t) ∧
    table p u v s t false = p (pick u s) (reversePattern (pick v t)) := by
  have hi (s : Bool) : (fun i => if u i then true else s) = pick u s := by
    funext i
    cases s <;> simp [pick, plusPattern]
  have hj (t : Bool) : (fun j => if v j then true else t) = pick v t := by
    funext j
    cases t <;> simp [pick, plusPattern]
  have hk (t : Bool) : (fun j => if v j then false else !t) = reversePattern (pick v t) := by
    funext j
    cases t <;> simp [pick, plusPattern, reversePattern]
  simp only [table, hi, Bool.false_eq_true, ↓reduceIte, hj, hk, and_self]

lemma signed_eq (s t : Bool) :
    signed (table (pair ν.val U V) u v) s t =
      (2 * marginal ν (pick u s) * marginal ν (pick v t)) *
        oddBias ν (pick u s) (pick v t) := by
  obtain ⟨hs,ht⟩ := sign_cell u v (pair ν.val U V) s t
  rw [signed, hs, ht]
  have hp := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) (positive ν (pick u s)))
    (positive ν (pick v t))
  exact (mul_div_cancel₀ _ hp.ne').symm

lemma unsigned_bounds
    (h : ∀ a b, pair ν.val U V a b ≤ 2 * marginal ν a * marginal ν b) (s t : Bool) :
    0 ≤ unsigned (table (pair ν.val U V) u v) s t ∧
    unsigned (table (pair ν.val U V) u v) s t ≤
      4 * marginal ν (pick u s) * marginal ν (pick v t) := by
  obtain ⟨hs,ht⟩ := sign_cell u v (pair ν.val U V) s t
  rw [unsigned, hs, ht]
  refine ⟨add_nonneg (pair_nonneg _ _ _) (pair_nonneg _ _ _), ?_⟩
  have he : marginal ν (reversePattern (pick v t)) = marginal ν (pick v t) :=
    pattern_mass_flip ν _
  exact (add_le_add (h _ _) (h _ _)).trans_eq (by rw [he]; ring)

theorem normalize {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ a b, pair ν.val U V a b ≤ 2 * marginal ν a * marginal ν b)
    (hu : marginal ν u ≤ marginal ν (plusPattern U))
    (hv : marginal ν v ≤ marginal ν (plusPattern V))
    (hb : Bound (table (pair ν.val U V) u v) ε) :
    |oddBias ν u v * oddBias ν (plusPattern U) (plusPattern V) -
      oddBias ν u (plusPattern V) * oddBias ν (plusPattern U) v| ≤ 16 * ε := by
  let A := table (pair ν.val U V) u v
  have hp := positive ν u
  have hq := positive ν v
  have hs := positive ν (plusPattern U)
  have ht := positive ν (plusPattern V)
  have h₁ := unsigned_bounds ν u v h false false
  have h₂ := unsigned_bounds ν u v h false true
  have h₃ := unsigned_bounds ν u v h true false
  simp only [pick, Bool.false_eq_true, ↓reduceIte] at h₁ h₂ h₃
  have hr : rowMass A ≤ 8 * marginal ν u * marginal ν (plusPattern V) := by
    unfold rowMass A
    linarith only [h₁.2, h₂.2, mul_le_mul_of_nonneg_left hv hp.le]
  have hc : colMass A ≤ 8 * marginal ν (plusPattern U) * marginal ν v := by
    unfold colMass A
    linarith only [h₁.2, h₃.2, mul_le_mul_of_nonneg_right hu hq.le]
  have hpq : 0 < 4 * marginal ν u * marginal ν (plusPattern U) *
      marginal ν v * marginal ν (plusPattern V) := by positivity
  apply (mul_le_mul_iff_right₀ hpq).mp
  have hd : determinant A =
      4 * marginal ν u * marginal ν (plusPattern U) * marginal ν v * marginal ν (plusPattern V) *
      (oddBias ν u v * oddBias ν (plusPattern U) (plusPattern V) -
        oddBias ν u (plusPattern V) * oddBias ν (plusPattern U) v) := by
    simp only [A, determinant, signed_eq, pick, Bool.false_eq_true, ↓reduceIte]
    ring
  rw [← abs_of_pos hpq, ← abs_mul, ← hd, abs_of_pos hpq]
  exact le_trans hb ((mul_le_mul (mul_le_mul_of_nonneg_left hr he) hc
    (add_nonneg h₁.1 h₃.1) (by positivity)).trans_eq (by ring))

end UniqueCFT.SignedPivot
end

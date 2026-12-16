module

public import UniqueCFT.Entropy.SSA.Bound
public import UniqueCFT.Entropy.SSA.Interpolation
import Mathlib.Tactic.Linarith

/-! Strong subadditivity for finite real positive semidefinite matrices.

The proof interpolates the entropy difference with spectral weights that
have the eigenvalues of the joint state and its marginal as their two
marginals. The derivative is controlled by a quadratic maximum. Restricting
its test matrices to the first two factors compares derivatives, and
continuity at the endpoints gives the entropy inequality. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open Matrix

open SSA

variable {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]

private theorem spectral_sum {A : Matrix ι ι ℝ} (h : A.PosSemidef) :
    ∑ i, (Resolution.spectral h).val i * Real.log ((Resolution.spectral h).val i) =
      -entropy A := by
  rw [entropy_eq h.isHermitian, neg_neg]
  rfl

/-- Strong subadditivity needs no normalization or strict positivity. -/
theorem strong_subadditivity {A : Matrix (ι × κ × τ) (ι × κ × τ) ℝ}
    (h : A.PosSemidef) :
    entropy A + entropy (traceRight (traceLeft A)) ≤
      entropy (traceRight (Matrix.reindex (Equiv.prodAssoc ι κ τ).symm
        (Equiv.prodAssoc ι κ τ).symm A)) + entropy (traceLeft A) := by
  have hr := reduce_posSemidef h
  have hm := Resolution.path_monotone (Resolution.spectral h)
    (Resolution.spectral (traceLeft_posSemidef h)) (Resolution.spectral hr)
    (Resolution.spectral (traceLeft_posSemidef hr))
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [Pi.sub_apply, Resolution.path_zero, Resolution.path_one, spectral_sum,
    traceLeft_reduce] at hm
  change _ ≤ entropy (reduce A) + _
  linarith

/-- Ordinary subadditivity follows by inserting a one-point middle factor. -/
theorem subadditivity {A : Matrix (ι × κ) (ι × κ) ℝ}
    (h : A.PosSemidef) (ht : A.trace = 1) :
    entropy A ≤ entropy (traceRight A) + entropy (traceLeft A) := by
  let x := Equiv.prodUnique ι Unit
  let z := Equiv.uniqueProd κ Unit
  let e := Equiv.prodCongr (Equiv.refl ι) z.symm
  let B := Matrix.reindex e e A
  have hB : B.PosSemidef := h.submatrix e.symm
  have hL : traceLeft B = Matrix.reindex z.symm z.symm (traceLeft A) := rfl
  have hR : reduce B = Matrix.reindex x.symm x.symm (traceRight A) := rfl
  have h0 : 0 ≤ entropy (traceRight (traceLeft B)) :=
    entropy_nonneg (traceRight_posSemidef (traceLeft_posSemidef hB))
      (by rw [trace_traceRight, trace_traceLeft, trace_reindex, ht])
  have hle := (le_add_of_nonneg_right h0).trans (strong_subadditivity hB)
  change entropy B ≤ entropy (reduce B) + entropy (traceLeft B) at hle
  rw [hL, hR, entropy_reindex, entropy_reindex, entropy_reindex] at hle
  exact hle

end UniqueCFT.Entropy
end

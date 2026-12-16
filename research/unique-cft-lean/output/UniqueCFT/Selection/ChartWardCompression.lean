module

public import UniqueCFT.Selection.ChartWardJet
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Abel

/-! Quantitative compression of the paired step. The two readouts
C and E can be rectangular, and the relation between the reduced and
the full derivative may contain an error. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.ChartWard

open scoped Matrix Matrix.Norms.Frobenius

variable {ι κ γ R : Type*} [Fintype ι] [Fintype κ]

/-- Pair a left and a right readout, which need not agree. -/
def pairing [CommRing R] (C : Matrix ι κ R) (H : Matrix ι ι R) (E : Matrix ι κ R) :
    Matrix κ κ R := Cᵀ * H * E

/-- Algebraic form of the antisymmetric error. -/
theorem compression_identity [CommRing R] [DecidableEq ι]
    {H : Matrix ι ι R} (hH : H.IsSymm) (B : Matrix ι ι R) (C E : Matrix ι κ R)
    (F : Matrix κ κ R) :
    let Z := E * F - (B - 1) * C
    pairing C H E * F - (pairing C H E * F)ᵀ =
      pairing C (H * B - Bᵀ * H) C + (pairing C H Z - (pairing C H Z)ᵀ) := by
  dsimp only [pairing]
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
    hH.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  abel

theorem norm_pairing (C : Matrix ι κ ℝ) (H : Matrix ι ι ℝ) (E : Matrix ι κ ℝ) :
    ‖pairing C H E‖ ≤ ‖C‖ * ‖H‖ * ‖E‖ := by
  have h := Matrix.frobenius_norm_mul Cᵀ H
  rw [Matrix.frobenius_norm_transpose] at h
  exact (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-- The two errors are measured independently, allowing the graph to
be evaluated at a nearby actual state instead of an exact fixed point. -/
theorem compression_bound [DecidableEq ι] {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (B : Matrix ι ι ℝ) (C E : Matrix ι κ ℝ) (F : Matrix κ κ ℝ) :
    ‖pairing C H E * F - (pairing C H E * F)ᵀ‖ ≤
      ‖C‖ * ‖H * B - Bᵀ * H‖ * ‖C‖ + 2 * (‖C‖ * ‖H‖ * ‖E * F - (B - 1) * C‖) := by
  rw [compression_identity hH B C E F]
  apply (norm_add_le _ _).trans
  refine add_le_add (norm_pairing _ _ _) ((norm_sub_le _ _).trans ?_)
  rw [Matrix.frobenius_norm_transpose, two_mul]
  exact add_le_add (norm_pairing _ _ _) (norm_pairing _ _ _)

/-- A change of the two readouts and the pairing is paid for once at
each of the three factors. -/
theorem pairing_change (C C' : Matrix ι κ ℝ) (H H' : Matrix ι ι ℝ)
    (E E' : Matrix ι κ ℝ) :
    ‖pairing C' H' E' - pairing C H E‖ ≤
      ‖C' - C‖ * ‖H'‖ * ‖E'‖ + ‖C‖ * ‖H' - H‖ * ‖E'‖ + ‖C‖ * ‖H‖ * ‖E' - E‖ := by
  have h : pairing C' H' E' - pairing C H E =
      pairing (C' - C) H' E' + pairing C (H' - H) E' + pairing C H (E' - E) := by
    simp only [pairing, Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (norm_pairing _ _ _) (norm_pairing _ _ _)))
    (norm_pairing _ _ _))

/-- Reducing the error of the graph relation to two independent
approximations, the perturbed graph and the readout intertwiner. -/
theorem graph_bound [Fintype γ] [DecidableEq γ] [DecidableEq ι]
    (A : Matrix γ γ ℝ) (B : Matrix ι ι ℝ) (F : Matrix κ κ ℝ)
    (J i : Matrix γ κ ℝ) (L : Matrix ι γ ℝ) :
    ‖(L * i) * F - (B - 1) * (L * J)‖ ≤
      ‖L‖ * ‖i * F - (A - 1) * J‖ + ‖L * A - B * L‖ * ‖J‖ := by
  have h : (L * i) * F - (B - 1) * (L * J) =
      L * (i * F - (A - 1) * J) + (L * A - B * L) * J := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]
    abel
  rw [h]
  exact (norm_add_le _ _).trans
    (add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _))

end UniqueCFT.Selection.ChartWard
end

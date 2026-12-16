module

public import UniqueCFT.Entropy.Kosaki.Variation
import Mathlib.Tactic.Linarith

/-! Quadratic minorants for comparison with strong tests. The bounded
optimizer is real. A recovery test may have a nonzero imaginary part,
which contributes to both squares and not to the linear term. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Matrix

variable {ι : Type*} [Fintype ι] {ρ σ : Matrix ι ι ℝ} {t : ℝ}

/-- Real part of the joint-state quadratic pairing against a real test. -/
def domainPair (ρ X Y : Matrix ι ι ℝ) := (ρ * (Yᵀ * X)).trace

/-- Real part of the product-state quadratic pairing against a real test. -/
def rangePair (σ X Y : Matrix ι ι ℝ) := (σ * (X * Yᵀ)).trace

/-- Joint-state square of a test with real and imaginary parts Y and Z. -/
def domainSquare (ρ Y Z : Matrix ι ι ℝ) := domainPair ρ Y Y + domainPair ρ Z Z

/-- Product-state square of the adjoint test. -/
def rangeSquare (σ Y Z : Matrix ι ι ℝ) := rangePair σ Y Y + rangePair σ Z Z

theorem rangePair_nonneg (h : σ.PosSemidef) (X : Matrix ι ι ℝ) :
    0 ≤ rangePair σ X X := by
  have hh := (h.conjTranspose_mul_mul_same X).trace_nonneg
  rwa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc, trace_mul_comm,
    Matrix.mul_assoc] at hh

theorem domainPair_nonneg (h : ρ.PosSemidef) (X : Matrix ι ι ℝ) :
    0 ≤ domainPair ρ X X := by
  simpa only [rangePair, domainPair, transpose_transpose] using rangePair_nonneg h Xᵀ

theorem rangePair_symm (h : σ.PosSemidef) (X Y : Matrix ι ι ℝ) :
    rangePair σ Y X = rangePair σ X Y := by
  have hs : σᵀ = σ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq
  unfold rangePair
  rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, hs, trace_mul_comm]

theorem range_minorant (h : σ.PosSemidef) (X Y Z : Matrix ι ι ℝ) :
    2 * rangePair σ X Y - rangeSquare σ Y Z ≤ rangePair σ X X := by
  have hh := rangePair_nonneg h (X - Y)
  have he : rangePair σ (X - Y) (X - Y) = rangePair σ X X - rangePair σ Y X -
      (rangePair σ X Y - rangePair σ Y Y) := by
    simp only [rangePair, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub]
  rw [he, rangePair_symm h X Y] at hh
  unfold rangeSquare
  linarith only [hh, rangePair_nonneg h Z]

theorem domain_minorant (h : ρ.PosSemidef) (X Y Z : Matrix ι ι ℝ) :
    2 * domainPair ρ X Y - domainSquare ρ Y Z ≤ domainPair ρ X X := by
  have hh := range_minorant h Xᵀ Yᵀ Zᵀ
  rw [rangePair_symm h Yᵀ Xᵀ] at hh
  simpa only [rangeSquare, domainSquare, rangePair, domainPair, transpose_transpose] using hh

theorem complex_objective_le_real (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (ht : 0 < t)
    (Y Z : Matrix ι ι ℝ) :
    2 * (ρ * Y).trace - (t * domainSquare ρ Y Z + rangeSquare σ Y Z) ≤
      objective ρ σ t Y := by
  change _ ≤ 2 * (ρ * Y).trace - (t * domainPair ρ Y Y + rangePair σ Y Y)
  unfold domainSquare rangeSquare
  linarith only [mul_nonneg ht.le (domainPair_nonneg hρ Z), rangePair_nonneg hσ Z]

end UniqueCFT.Entropy.Kosaki
end

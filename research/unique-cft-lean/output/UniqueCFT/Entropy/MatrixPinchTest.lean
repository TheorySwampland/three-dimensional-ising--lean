module

public import UniqueCFT.Entropy.MatrixPinch
public import UniqueCFT.Entropy.MatrixEventual
import Mathlib.Tactic.Linarith

/-!
# Variational tests for dephased states

Pinching a test preserves its joint linear term against the measured
state, and can only decrease the two quadratic penalties. On a test
already respecting the record all three pairings can be computed in the
original, unmeasured state.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open Matrix Mutual
open scoped Kronecker

namespace Mutual

theorem product_readPair {U V A B L R : Type*} [Fintype U] [Fintype V]
    [DecidableEq L] [DecidableEq R] (e : U ≃ A × L) (f : V ≃ B × R)
    (ρ : Matrix (U × V) (U × V) ℝ) :
    product (readPair e f ρ) = readPair e f (product ρ) := by
  rw [product, traceRight_readPair, traceLeft_readPair, product]
  simpa only [one_smul] using
    (readPair_smul_product e f 1 (traceRight ρ) (traceLeft ρ)).symm

end Mutual

namespace Kosaki

variable {U A L : Type*} [Fintype U] [DecidableEq L] (e : U ≃ A × L)
    {ρ σ : Matrix U U ℝ}

theorem domainPair_readOn (ρ X Y : Matrix U U ℝ) :
    domainPair (readOn e ρ) X (readOn e Y) = domainPair ρ (readOn e X) (readOn e Y) := by
  rw [domainPair, domainPair, trace_readOn_mul, ← readOn_transpose, readOn_mul_left]

theorem rangePair_readOn (σ X Y : Matrix U U ℝ) :
    rangePair (readOn e σ) X (readOn e Y) = rangePair σ (readOn e X) (readOn e Y) := by
  rw [rangePair, rangePair, trace_readOn_mul, ← readOn_transpose, readOn_mul_right]

theorem domainSquare_readOn (ρ : Matrix U U ℝ) {X Y : Matrix U U ℝ}
    (hx : readOn e X = X) (hy : readOn e Y = Y) :
    domainSquare (readOn e ρ) X Y = domainSquare ρ X Y := by
  have he (T : Matrix U U ℝ) (ht : readOn e T = T) :
      domainPair (readOn e ρ) T T = domainPair ρ T T := by
    simpa only [ht] using domainPair_readOn e ρ T T
  rw [domainSquare, domainSquare, he X hx, he Y hy]

theorem rangeSquare_readOn (σ : Matrix U U ℝ) {X Y : Matrix U U ℝ}
    (hx : readOn e X = X) (hy : readOn e Y = Y) :
    rangeSquare (readOn e σ) X Y = rangeSquare σ X Y := by
  have he (T : Matrix U U ℝ) (ht : readOn e T = T) :
      rangePair (readOn e σ) T T = rangePair σ T T := by
    simpa only [ht] using rangePair_readOn e σ T T
  rw [rangeSquare, rangeSquare, he X hx, he Y hy]

variable [Fintype A] [DecidableEq A] [Fintype L]

theorem domainPair_readOn_le (h : ρ.PosSemidef) (X : Matrix U U ℝ) :
    domainPair ρ (readOn e X) (readOn e X) ≤ domainPair (readOn e ρ) X X := by
  have ht := domain_minorant (readOn_posSemidef e h) X (readOn e X) 0
  rw [domainSquare, domainPair_readOn, domainPair_readOn, readOn_idem] at ht
  have hz : domainPair (readOn e ρ) 0 0 = 0 := by simp [domainPair]
  linarith only [ht, hz]

theorem rangePair_readOn_le (h : σ.PosSemidef) (X : Matrix U U ℝ) :
    rangePair σ (readOn e X) (readOn e X) ≤ rangePair (readOn e σ) X X := by
  have ht := range_minorant (readOn_posSemidef e h) X (readOn e X) 0
  rw [rangeSquare, rangePair_readOn, rangePair_readOn, readOn_idem] at ht
  have hz : rangePair (readOn e σ) 0 0 = 0 := by simp [rangePair]
  linarith only [ht, hz]

theorem objective_readOn_le (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) {t : ℝ} (ht : 0 ≤ t)
    (X : Matrix U U ℝ) :
    objective (readOn e ρ) (readOn e σ) t X ≤ objective ρ σ t (readOn e X) := by
  rw [objective, objective, trace_readOn_mul]
  exact sub_le_sub_left (add_le_add
    (mul_le_mul_of_nonneg_left (domainPair_readOn_le e hρ X) ht)
    (rangePair_readOn_le e hσ X)) _

end Kosaki
end UniqueCFT.Entropy
end

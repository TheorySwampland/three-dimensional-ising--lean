module

public import NonzeroQFT.InsertionOSPolynomial
import Mathlib.Algebra.Order.Chebyshev

/-! Passage of uniform insertion moment estimates from words to finite polynomials. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

variable {μ : FieldLaw} {m : FieldMirror}

/-- A common growth factor for words gives the same factor for each finite polynomial,
with the largest word degree in its support. -/
theorem polynomial_norm_sq_le_of_word (D : Datum μ m) (T : State D →ₗ[ℂ] State D)
    (P : Word m →₀ ℂ) {R S : ℝ} (hR : 1 ≤ R) (hS : 0 ≤ S)
    {C : Word m → ℝ} (hC : ∀ u, 0 ≤ C u)
    (hword : ∀ u, ‖T (word D u)‖^2 ≤ C u * R^(2*u.length) * S) :
    ‖T (polynomial D P)‖^2 ≤
      ((P.support.card : ℝ) * ∑ u ∈ P.support, ‖P u‖^2 * C u) *
        R^(2 * P.support.sup List.length) * S := by
  classical
  have hdecomp : T (polynomial D P) = ∑ u ∈ P.support, P u • T (word D u) := by
    conv_lhs => rw [← P.sum_single]
    simp only [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finsupp.smul_single_one, map_smul, map_smul]
    rfl
  let d := P.support.sup List.length
  have heach (u : Word m) (hu : u ∈ P.support) :
      ‖P u • T (word D u)‖^2 ≤ (‖P u‖^2*C u) * (R^(2*d)*S) := by
    rw [norm_smul, mul_pow]
    apply (mul_le_mul_of_nonneg_left (hword u) (sq_nonneg _)).trans
    have hpow : R^(2*u.length) ≤ R^(2*d) :=
      pow_le_pow_right₀ hR (Nat.mul_le_mul_left 2 (Finset.le_sup hu))
    calc
      _ ≤ ‖P u‖ ^ 2 * (C u * R ^ (2 * d) * S) := by gcongr; exact hC u
      _ = _ := by ring
  rw [hdecomp]
  calc
    _ ≤ (∑ u ∈ P.support, ‖P u • T (word D u)‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ (P.support.card : ℝ) * ∑ u ∈ P.support, ‖P u • T (word D u)‖^2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ (P.support.card : ℝ) * ∑ u ∈ P.support, (‖P u‖^2*C u) * (R^(2*d)*S) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum heach) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

module

public import UniqueCFT.Entropy.SSA.Variation
import Mathlib.Tactic.Ring

/-! Solving the Sylvester equation in mixed eigenbases. A solution
factoring on the right through the first density kills its entire kernel.
This fixes the ambiguity at simultaneous zero eigenvalues. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Matrix SSA

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ χ : Matrix ι ι ℝ} {t : ℝ}

private theorem coordinates_injective (D : Resolution ρ) (E : Resolution χ) :
    Function.Injective (D.coordinates E) := by
  have inv (X : Matrix ι ι ℝ) : E.U * D.coordinates E X * D.Uᵀ = X := by
    rw [Resolution.coordinates, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      E.right, Matrix.one_mul, Matrix.mul_assoc, D.right, Matrix.mul_one]
  exact Function.LeftInverse.injective (g := fun Y => E.U * Y * D.Uᵀ) inv

private theorem coordinates_right (D : Resolution ρ) (E : Resolution χ)
    (X : Matrix ι ι ℝ) : D.coordinates E (X * ρ) = D.coordinates E X * diagonal D.val := by
  have hx : ρ * D.U = D.U * diagonal D.val := by
    conv_lhs => arg 1; rw [D.factor]
    rw [Matrix.mul_assoc, D.left, Matrix.mul_one]
  simp only [Resolution.coordinates, Matrix.mul_assoc, hx]

private theorem coordinates_left (D : Resolution ρ) (E : Resolution χ)
    (X : Matrix ι ι ℝ) : D.coordinates E (χ * X) = diagonal E.val * D.coordinates E X := by
  have hx : E.Uᵀ * χ = diagonal E.val * E.Uᵀ := by
    conv_lhs => arg 2; rw [E.factor]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, E.left, Matrix.one_mul]
  simp only [Resolution.coordinates, ← Matrix.mul_assoc, hx]

/-- The Sylvester equation is diagonal in the two spectral bases. -/
theorem sylvester_iff (D : Resolution ρ) (E : Resolution χ) (t : ℝ)
    (X : Matrix ι ι ℝ) :
    χ * X + t • (X * ρ) = ρ ↔
      ∀ i j, (E.val i + t * D.val j) * D.coordinates E X i j =
        D.val j * D.overlap E i j := by
  have hsum : D.coordinates E (χ * X + t • (X * ρ)) =
      D.coordinates E (χ * X) + t • D.coordinates E (X * ρ) := by
    simp only [Resolution.coordinates, Matrix.mul_add, Matrix.add_mul,
      Matrix.smul_mul, Matrix.mul_smul]
  have hρ : D.coordinates E ρ = D.overlap E * diagonal D.val := by
    simpa only [Matrix.one_mul, Resolution.coordinates, Matrix.mul_one, Resolution.overlap]
      using coordinates_right D E 1
  rw [← (coordinates_injective D E).eq_iff, hsum, hρ, coordinates_left, coordinates_right,
    ← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [Matrix.add_apply, diagonal_mul, Matrix.smul_apply, smul_eq_mul, mul_diagonal,
    mul_diagonal, add_mul, mul_comm (D.val j) (D.overlap E i j)]
  rw [mul_comm (D.coordinates E X i j) (D.val j), mul_assoc]

/-- A supported solution exists even when both matrices have zero modes. -/
theorem exists_supported_solution (D : Resolution ρ) (E : Resolution χ) (ht : 0 < t) :
    ∃ X : Matrix ι ι ℝ, χ * X + t • (X * ρ) = ρ ∧
      (∀ v, ρ *ᵥ v = 0 → X *ᵥ v = 0) ∧
      ∀ i j, D.coordinates E X i j =
        D.val j * D.overlap E i j / (E.val i + t * D.val j) := by
  obtain ⟨Z, hZ⟩ := D.coordinates_surjective E
    (.of fun i j => D.overlap E i j / (E.val i + t * D.val j))
  have hx (i j : ι) : D.coordinates E (Z * ρ) i j =
      D.val j * D.overlap E i j / (E.val i + t * D.val j) := by
    rw [coordinates_right, hZ, mul_diagonal, Matrix.of_apply]
    ring
  refine ⟨Z * ρ, (sylvester_iff D E t _).mpr ?_, ?_, hx⟩
  · intro i j
    rw [hx]
    rcases (D.nonneg j).eq_or_lt with hz | hp
    · simp [← hz]
    · exact mul_div_cancel₀ _
        (add_pos_of_nonneg_of_pos (E.nonneg i) (mul_pos ht hp)).ne'
  · intro v hv
    rw [← mulVec_mulVec, hv, mulVec_zero]

end UniqueCFT.Entropy.Kosaki
end

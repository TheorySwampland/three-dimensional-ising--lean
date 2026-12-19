module

public import StressTensor.IsingIII.DoubleCone.Euclidean.Identity
import StressTensor.IsingIII.WardCharge.Conformal.Curve.Weight

/-! The positive length scale of h cancels the factors from inversion
and the final dilation. Either tuple of insertions may be empty. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

open WardCharge.Conformal.Curve (weight weight_ratio)

variable {k m : ℕ} {x : Config 2 k} {y : Config 2 m}

/-- The complete scalar multiplier is strictly positive away from the pole. -/
theorem euclidean_weight_pos (Δ : ℝ) (hx : ∀ i, x i ≠ ex) (hy : ∀ j, y j ≠ ex) :
    0 < (∏ i, euclideanScale (x i) ^ 3) * (∏ j, euclideanScale (y j) ^ Δ) :=
  mul_pos (Finset.prod_pos fun i _ => pow_pos (euclideanScale_pos (hx i)) _)
    (Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (euclideanScale_pos (hy j)) _)

/-- The numerator 2 in the length scale comes from the final dilation.
The denominator is the square distance to the inversion pole. -/
theorem euclidean_weight_cancel (Δ : ℝ) (hx : ∀ i, x i ≠ ex) (hy : ∀ j, y j ≠ ex) :
    ((∏ i, euclideanScale (x i) ^ 3) * (∏ j, euclideanScale (y j) ^ Δ)) *
      ((2 : ℝ) ^ (-(3 * (k : ℝ) + (m : ℝ) * Δ)) *
        ((∏ i, radius (x i - ex) ^ 6) * (∏ j, radius (y j - ex) ^ (2 * Δ)))) = 1 := by
  have hratio := weight_ratio Δ x y (r := 2) zero_lt_two euclideanDenom
    (fun i => euclideanDenom_pos (hx i)) (fun j => euclideanDenom_pos (hy j))
  have hpow (v : Point 2) : (radius v ^ 2) ^ Δ = radius v ^ (2 * Δ) := by
    simpa using (Real.rpow_natCast_mul (show 0 ≤ radius v from Real.sqrt_nonneg _) 2 Δ).symm
  have hjac : weight Δ x y euclideanDenom =
      (∏ i, radius (x i - ex) ^ 6) * (∏ j, radius (y j - ex) ^ (2 * Δ)) := by
    simp only [weight, euclideanDenom_eq, ← pow_mul, Nat.reduceMul, hpow]
  rw [hjac] at hratio
  simp only [weight, ← div_eq_mul_inv] at hratio
  unfold euclideanScale
  rw [mul_left_comm, hratio, Real.rpow_neg zero_le_two,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos zero_lt_two _).ne']

end StressTensor.IsingIII.DoubleCone
end

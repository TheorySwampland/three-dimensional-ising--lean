module

public import StressTensor.IsingIII.WardCharge.Conformal.Curve.Pole
import Mathlib.Tactic.Ring

/-! Multiplicative conformal weights in the stress and magnetic slots.
These identities work unchanged for empty tuples of either species. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Conformal.Curve

open Filter QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open UniqueCFT (specialDenom specialMap sqLength radius_sq sqLength_pos)
open UniqueCFT.Observation (localFrame localFrame_mulVec)
open UniqueCFT.Kelvin (inv)
open scoped Topology

variable {k m : ℕ}

def weight (Δ : ℝ) (x : Config 2 k) (y : Config 2 m) (s : Point 2 → ℝ) : ℝ :=
  (∏ i, s (x i) ^ 3) * (∏ j, s (y j) ^ Δ)

theorem weight_mul (Δ : ℝ) (x : Config 2 k) (y : Config 2 m)
    (s w : Point 2 → ℝ) (hs : ∀ j, 0 ≤ s (y j)) (hw : ∀ j, 0 ≤ w (y j)) :
    weight Δ x y (fun u => s u * w u) = weight Δ x y s * weight Δ x y w := by
  simp only [weight, mul_pow, fun j => Real.mul_rpow (hs j) (hw j) (z := Δ),
    Finset.prod_mul_distrib]
  ring

theorem weight_const (Δ : ℝ) (x : Config 2 k) (y : Config 2 m) {r : ℝ} (hr : 0 < r) :
    weight Δ x y (fun _ => r) = r ^ (3 * (k : ℝ) + (m : ℝ) * Δ) := by
  rw [Real.rpow_add hr, mul_comm (m : ℝ) Δ, Real.rpow_mul_natCast hr.le,
    Real.rpow_mul_natCast hr.le]
  simp only [weight, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    show r ^ (3 : ℝ) = r ^ 3 by simp]

theorem weight_ratio (Δ : ℝ) (x : Config 2 k) (y : Config 2 m) {r : ℝ} (hr : 0 < r)
    (d : Point 2 → ℝ) (hx : ∀ i, 0 < d (x i)) (hy : ∀ j, 0 < d (y j)) :
    weight Δ x y (fun u => r * (d u)⁻¹) * weight Δ x y d =
      r ^ (3 * (k : ℝ) + (m : ℝ) * Δ) := by
  rw [← weight_mul Δ x y _ d (fun j => (mul_pos hr (inv_pos.mpr (hy j))).le)
    (fun j => (hy j).le), ← weight_const Δ x y hr]
  simp only [weight, fun i => inv_mul_cancel_right₀ (hx i).ne' r,
    fun j => inv_mul_cancel_right₀ (hy j).ne' r]

theorem weight_offset (Δ : ℝ) (x : Config 2 k) (y : Config 2 m) {b : Point 2} (hb : b ≠ 0) :
    weight Δ x y (specialDenom b) =
      (sqLength b)⁻¹ ^ (-(3 * (k : ℝ) + (m : ℝ) * Δ)) *
        ((∏ i, radius (offset b (x i)) ^ 6) * (∏ j, radius (offset b (y j)) ^ (2 * Δ))) := by
  have hq := sqLength_pos hb
  rw [show specialDenom b = _ from funext (denom_offset hb),
    weight_mul Δ x y (fun _ => sqLength b) (fun z => radius (offset b z) ^ 2)
      (fun _ => hq.le) (fun _ => sq_nonneg _),
    weight_const Δ x y hq, Real.inv_rpow hq.le, Real.rpow_neg hq.le, inv_inv]
  have hm (v : Point 2) : (radius v ^ 2) ^ Δ = radius v ^ (2 * Δ) := by
    simpa using (Real.rpow_natCast_mul (show 0 ≤ radius v from Real.sqrt_nonneg _) 2 Δ).symm
  simp only [weight, ← pow_mul, Nat.reduceMul, hm]

end StressTensor.IsingIII.WardCharge.Conformal.Curve
end

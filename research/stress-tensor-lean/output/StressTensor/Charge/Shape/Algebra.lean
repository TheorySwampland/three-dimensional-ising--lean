module

public import StressTensor.Charge.Basic
public import UniqueCFT.Conformal.Kelvin.Test
import StressTensor.Template
import StressTensor.ThreePoint.Weight

/-! Contraction of the annular strain with the polarized three-point
tensor. Rescaling the inverted displacement by −t removes its pole. -/

@[expose] public section
noncomputable section
namespace StressTensor.Charge.Shape

open Matrix QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

/-- Contraction of the dyad u ⊗ u with the traceless projector along v. -/
def angular (u v : Point 2) : ℝ :=
  (radius v ^ 2)⁻¹ * (u ⬝ᵥ v) ^ 2 - (1 / 3 : ℝ) * radius u ^ 2

theorem contract_dyads (u v : Point 2) :
    contract (vecMulVec u u) (vecMulVec v v) = (u ⬝ᵥ v) ^ 2 := by
  simp only [contract, vecMulVec_apply, sq, dotProduct, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem shell_project (χ : ℝ → ℝ) (u z a b : Point 2) :
    contract (shell χ u) (threePointTensor z a b) =
      2 * deriv χ (radius u ^ 2) * angular u (Kelvin.inv (a - z) - Kelvin.inv (b - z)) := by
  let v := Kelvin.inv (a - z) - Kelvin.inv (b - z)
  change contract ((2 * deriv χ (radius u ^ 2)) • vecMulVec u u)
    ((radius v ^ 2)⁻¹ • vecMulVec v v - (1 / 3 : ℝ) • (1 : Tensor)) = _
  rw [contract_smul_left, contract_comm, contract_sub_left, contract_smul_left,
    contract_smul_left, contract_one, trace_vecMulVec, contract_comm, contract_dyads,
    ← radius_sq_eq_dotProduct]
  rfl

theorem angular_smul (u v : Point 2) {r : ℝ} (hr : r ≠ 0) :
    angular u (r • v) = angular u v := by
  rw [angular, angular, radius_sq, sqLength_smul, ← radius_sq, dotProduct_smul,
    smul_eq_mul, mul_pow, mul_inv, mul_mul_mul_comm,
    inv_mul_cancel₀ (pow_ne_zero 2 hr), one_mul]

theorem angular_self (u : Point 2) :
    angular u u = (2 / 3 : ℝ) * radius u ^ 2 := by
  rw [angular, ← radius_sq_eq_dotProduct, sq (radius u ^ 2),
    ← mul_assoc, inv_mul_mul_self]
  ring

theorem scale_inversion {t : ℝ} (ht : t ≠ 0) (v : Point 2) :
    t • Kelvin.inv (t • v) = Kelvin.inv v := by
  rw [Kelvin.inv, Kelvin.inv, radius_sq, sqLength_smul, ← radius_sq,
    smul_smul, smul_smul, mul_inv]
  congr 1
  field_simp

def direction (t : ℝ) (u x y : Point 2) : Point 2 :=
  Kelvin.inv (u - t • x) + t • Kelvin.inv (e + t ^ 2 • y - t • u)

theorem direction_identity {t : ℝ} (ht : 0 < t) (u x y : Point 2) :
    -(t : ℝ) • (Kelvin.inv (t ^ 2 • x - t • u) - Kelvin.inv (e + t ^ 2 • y - t • u)) =
      direction t u x y := by
  have he : t ^ 2 • x - t • u = (-t) • (u - t • x) := by
    rw [neg_smul, smul_sub, smul_smul, sq, neg_sub]
  rw [he, smul_sub, scale_inversion (neg_ne_zero.mpr ht.ne'), neg_smul, sub_neg_eq_add]
  rfl

def regular (Δ : ℝ) (χ : ℝ → ℝ) (t : ℝ) (u x y : Point 2) : ℝ :=
  radius (t ^ 2 • x - (e + t ^ 2 • y)) ^ (3 - 2 * Δ) /
    (radius (u - t • x) ^ 3 * radius (t • u - (e + t ^ 2 • y)) ^ 3) *
    (2 * deriv χ (radius u ^ 2) * angular u (direction t u x y))

theorem profile_pos (Δ : ℝ) (χ : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (u x y : Point 2) :
    profile Δ χ t u x y = regular Δ χ t u x y := by
  have he : t • u - t ^ 2 • x = t • (u - t • x) := by
    rw [smul_sub, smul_smul, sq]
  rw [profile, ite_eq_left ht]
  dsimp only
  rw [shell_project, ← angular_smul _ _ (neg_ne_zero.mpr ht.ne'), direction_identity ht,
    he, ThreePoint.scaled_radius ht, mul_pow, mul_assoc (t ^ 3) (radius (u - t • x) ^ 3),
    div_mul_eq_div_div_swap,
    mul_div_cancel₀ _ (pow_ne_zero 3 ht.ne')]
  rfl

theorem regular_zero (Δ : ℝ) (χ : ℝ → ℝ) (u x y : Point 2) (hu : u ≠ 0) :
    regular Δ χ 0 u x y = (2 / 3 : ℝ) * (2 * deriv χ (radius u ^ 2) / radius u) := by
  have hr := radius_pos_of_ne _ hu
  have he : radius (-e) = 1 := by norm_num [radius, e, Fin.sum_univ_succ]
  simp only [regular, direction, zero_pow (by decide : 2 ≠ 0), zero_smul, add_zero, zero_sub,
    sub_zero, he, Real.one_rpow, one_pow, mul_one, Kelvin.inv,
    angular_smul u u (inv_ne_zero (pow_ne_zero 2 hr.ne')), angular_self]
  field_simp

end StressTensor.Charge.Shape
end

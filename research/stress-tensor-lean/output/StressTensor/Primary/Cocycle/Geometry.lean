module

public import StressTensor.Primary.Motion
public import UniqueCFT.Conformal.Radial.FactorGeometry

/-! Inverted coordinates around the first stress. For a nonzero shift b,
the point map factors through a similarity and a unit inversion, keeping
the first stress at a finite point. -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary.Cocycle

open QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint

variable {b z : Point 2}

/-- The similarity applied after the first coordinate inversion. -/
def chart (b z : Point 2) : Point 2 :=
  move (inversionMatrix b) b (sqLength b) (Kelvin.inv z)

def back (b u : Point 2) : Point 2 :=
  Kelvin.inv ((sqLength b)⁻¹ • (inversionMatrix b).mulVec (u - b))

theorem chart_injective (hb : b ≠ 0) : Function.Injective (chart b) :=
  (move_injective (reflection_orthogonal hb) b (sqLength_pos hb)).comp Kelvin.inv_bijective.1

theorem chart_back (hb : b ≠ 0) (u : Point 2) : chart b (back b u) = u := by
  rw [chart, back, Kelvin.inv_inv, move, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    reflection_sq hb, Matrix.one_mulVec, smul_inv_smul₀ (sqLength_pos hb).ne', sub_add_cancel]

theorem back_injective (hb : b ≠ 0) : Function.Injective (back b) :=
  (show Function.LeftInverse (chart b) (back b) from chart_back hb).injective

@[simp] theorem chart_zero (b : Point 2) : chart b 0 = b := by simp [chart, move]

@[simp] theorem back_self (b : Point 2) : back b b = 0 := by simp [back]

theorem chart_as_point (hb : b ≠ 0) (z : Point 2) :
    chart b z = Radial.Factor.point b (Kelvin.inv z) := by
  have h := sqLength_pos hb
  rw [chart, move, reflection_apply, radius_sq, Radial.Factor.point]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp
  ring

theorem chart_self (hb : b ≠ 0) : chart b b = 0 := by
  have h : 0 < sqLength b := sqLength_pos hb
  rw [chart_as_point hb, Radial.Factor.point, Kelvin.inv, radius_sq,
    smul_inv_smul₀ h.ne', dotProduct_smul, smul_eq_mul, show b ⬝ᵥ b = sqLength b from rfl,
    inv_mul_cancel₀ h.ne', show (1 : ℝ) - 2 * 1 = -1 by norm_num, neg_one_smul, add_neg_cancel]

theorem chart_ne (hb : b ≠ 0) (hz : z ≠ b) : chart b z ≠ 0 := by
  rw [← chart_self hb]
  exact (chart_injective hb).ne hz

theorem shift_position (hb : b ≠ 0) (hz : z ≠ 0) (hzb : z ≠ b) :
    Kelvin.inv (chart b z) - Kelvin.inv b = Kelvin.inv (z - b) := by
  have hi : Kelvin.inv z ≠ 0 := mt Kelvin.inv_eq_zero.mp hz
  have he := Radial.Factor.points hb (Kelvin.inv_bijective.1.ne hzb) hi
  rw [Kelvin.inv_inv] at he
  rw [chart_as_point hb, ← he, Kelvin.inv_inv]

theorem chart_radius (hb : b ≠ 0) (hz : z ≠ 0) (hzb : z ≠ b) :
    radius (chart b z) = radius b * radius (z - b) / radius z := by
  have h := Radial.Factor.radius_product hb (Kelvin.inv_bijective.1.ne hzb)
  rw [← chart_as_point hb, shift_position hb hz hzb, Kelvin.radius_inv hz,
    Kelvin.radius_inv (sub_ne_zero.mpr hzb), ← div_eq_mul_inv, ← div_eq_mul_inv] at h
  rw [(div_eq_iff (radius_pos_of_ne _ (sub_ne_zero.mpr hzb)).ne').mp h]
  ring

end StressTensor.Primary.Cocycle
end

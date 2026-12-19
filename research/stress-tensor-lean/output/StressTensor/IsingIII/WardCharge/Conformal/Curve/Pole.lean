module

public import StressTensor.IsingIII.WardCharge.Conformal.Orbit
public import UniqueCFT.Observation.MaskFrame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Factor a special conformal map with nonzero parameter through its
pole. The orthogonal part is a product of two reflections, valid at the
origin as well as every other regular point. -/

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

variable {b x : Point 2}

/-- Translation moving the pole of the special map to zero. -/
def offset (b x : Point 2) : Point 2 := x - inv b

theorem denom_offset (hb : b ≠ 0) (x : Point 2) :
    specialDenom b x = sqLength b * radius (offset b x) ^ 2 := by
  have hn : b ⬝ᵥ b ≠ 0 := (sqLength_pos hb).ne'
  simp only [offset, inv, radius_sq, specialDenom, sqLength, sub_dotProduct,
    dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm x b]
  field_simp
  ring

theorem offset_ne (hb : b ≠ 0) (hx : 0 < specialDenom b x) : offset b x ≠ 0 := by
  intro h
  rw [denom_offset hb, h] at hx
  simp [radius] at hx

/-- The first reflection moves the inverted, translated point to the
orthogonal chart of the special map. -/
theorem reflection_offset (hb : b ≠ 0) (hx : 0 < specialDenom b x) :
    (inversionMatrix b).mulVec (offset b x) =
      specialDenom b x • (specialMap b x + inv b) := by
  have hn : b ⬝ᵥ b ≠ 0 := (sqLength_pos hb).ne'
  rw [TwoPoint.reflection_apply, specialMap, smul_add, smul_inv_smul₀ hx.ne']
  funext i
  simp only [offset, inv, radius_sq, specialDenom, sqLength, dotProduct_sub, dotProduct_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem map_eq (hb : b ≠ 0) (hx : 0 < specialDenom b x) :
    specialMap b x =
      (sqLength b)⁻¹ • (inversionMatrix b).mulVec (inv (offset b x)) + -inv b := by
  have he : inv (offset b x) = (radius (offset b x) ^ 2)⁻¹ • offset b x := rfl
  rw [he, Matrix.mulVec_smul, reflection_offset hb hx, smul_smul, ← mul_inv,
    ← denom_offset hb, inv_smul_smul₀ hx.ne', add_neg_cancel_right]

theorem frame_eq (hb : b ≠ 0) (hx : 0 < specialDenom b x) :
    localFrame b x = inversionMatrix b * inversionMatrix (offset b x) := by
  rw [Matrix.ext_iff_mulVec]
  intro v
  rw [localFrame_mulVec, ← Matrix.mulVec_mulVec, TwoPoint.reflection_apply (offset b x),
    Matrix.mulVec_sub, Matrix.mulVec_smul, reflection_offset hb hx, TwoPoint.reflection_apply b,
    denom_offset hb]
  have hq := (UniqueCFT.radius_pos_of_ne _ (offset_ne hb hx)).ne'
  have hn := (sqLength_pos hb).ne'
  funext i
  simp only [show offset b x ⬝ᵥ v = x ⬝ᵥ v - (sqLength b)⁻¹ * (b ⬝ᵥ v) by
    rw [offset, inv, sub_dotProduct, radius_sq, smul_dotProduct, smul_eq_mul],
    sub_dotProduct, smul_dotProduct, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, inv, radius_sq b]
  field_simp
  ring

end StressTensor.IsingIII.WardCharge.Conformal.Curve
end

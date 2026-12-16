module

public import UniqueCFT.Conformal.Kelvin.Test
public import UniqueCFT.Geometry.Generator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A translated Kelvin inversion factors into two inversions,
a reflection, a positive similarity and a translation. We compute
the coordinates on test functions together with their scalar weights. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Factor

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory

variable {x y : Point 2}

def point (y x : Point 2) := sqLength y • x + (1-2*(y ⬝ᵥ x)) • y

theorem distance (hy : y ≠ 0) (x : Point 2) :
    sqLength y * sqLength (x-Kelvin.inv y) = specialDenom y x := by
  have h := sqLength_pos hy
  rw [Kelvin.inv,radius_sq]
  unfold specialDenom sqLength at *
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,dotProduct_comm x y]
  field_simp
  ring

theorem positive (hy : y ≠ 0) (hx : x ≠ Kelvin.inv y) : 0 < specialDenom y x := by
  rw [← distance hy]
  exact mul_pos (sqLength_pos hy) (sqLength_pos (sub_ne_zero.mpr hx))

theorem point_mirror (hy : y ≠ 0) (x : Point 2) :
    let z := sqLength y • (x-Kelvin.inv y)
    z - (2*(z ⬝ᵥ y)/sqLength y) • y = point y x := by
  have h := sqLength_pos hy
  dsimp only
  rw [Kelvin.inv,radius_sq,smul_sub,smul_inv_smul₀ h.ne',point]
  simp only [sub_dotProduct,smul_dotProduct,smul_eq_mul,dotProduct_comm x y]
  funext i
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  unfold sqLength at *
  field_simp
  ring

theorem point_sq (y x : Point 2) : sqLength (point y x) = sqLength y * specialDenom y x := by
  simp only [sqLength,point,specialDenom,add_dotProduct,dotProduct_add,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,dotProduct_comm x y]
  ring

theorem second (hy : y ≠ 0) (hx : x ≠ Kelvin.inv y) :
    Kelvin.inv (point y x) - Kelvin.inv y = specialMap y x := by
  have h := sqLength_pos hy
  have hp := positive hy hx
  rw [Kelvin.inv,radius_sq,point_sq,Kelvin.inv,radius_sq,specialMap,point]
  funext i
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  unfold specialDenom
  ring

theorem points (hy : y ≠ 0) (hx : x ≠ Kelvin.inv y) (hz : x ≠ 0) :
    Kelvin.inv (Kelvin.inv (point y x)-Kelvin.inv y) = Kelvin.inv x-y := by
  have h := sqLength_pos hz
  have hp := positive hy hx
  rw [second hy hx,Kelvin.inv,radius_sq,sqLength_specialMap hp,Kelvin.inv,
    radius_sq,specialMap]
  funext i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp

theorem nonnegative (x : Point 2) : 0 ≤ radius x := Real.sqrt_nonneg _

theorem radius_product (hy : y ≠ 0) (hx : x ≠ Kelvin.inv y) :
    radius (point y x) * radius (Kelvin.inv (point y x)-Kelvin.inv y) =
      radius y * radius x := by
  have hp := positive hy hx
  apply (sq_eq_sq₀ (mul_nonneg (nonnegative (point y x)) (nonnegative (Kelvin.inv (point y x)-Kelvin.inv y)))
    (mul_nonneg (nonnegative y) (nonnegative x))).mp
  rw [mul_pow,mul_pow,radius_sq,radius_sq,radius_sq,radius_sq,point_sq,
    second hy hx,sqLength_specialMap hp]
  field_simp

theorem weight (hy : y ≠ 0) (hx : x ≠ Kelvin.inv y) (Δ : ℝ) :
    (sqLength y)⁻¹ ^ (Δ-3) * (radius (point y x) ^ (2*Δ-6) *
      radius (Kelvin.inv (point y x)-Kelvin.inv y) ^ (2*Δ-6)) = radius x ^ (2*Δ-6) := by
  have hp := radius_pos_of_ne y hy
  have hy' := sqLength_pos hy
  rw [← Real.mul_rpow (nonnegative (point y x)) (nonnegative (Kelvin.inv (point y x)-Kelvin.inv y)),radius_product hy hx,
    Real.mul_rpow hp.le (nonnegative x),← mul_assoc,Real.inv_rpow hy'.le,
    ← radius_sq,← Real.rpow_natCast_mul hp.le]
  rw [show (↑(2:ℕ) : ℝ)*(Δ-3) = 2*Δ-6 by push_cast; ring,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hp _).ne',one_mul]

end UniqueCFT.Radial.Factor
end

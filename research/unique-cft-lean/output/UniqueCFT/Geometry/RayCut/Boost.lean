module

public import UniqueCFT.Geometry.RayCut.Region
public import UniqueCFT.Geometry.Wedge.Boost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A boost changes the depth and height reciprocally. Consequently
the removal of arbitrarily small square tubes suffices for all sizes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RayCut

open Wedge Set

variable {r a b : ℝ}

theorem boost_depth (hr : 0 < r) (a : ℝ) (p : Point) :
    depth a (boost r p) = depth (a * r) p / r := by
  rw [depth, depth, boost]
  dsimp only
  field_simp

theorem boost_height (hr : 0 < r) (a : ℝ) (p : Point) :
    height a (boost r p) = r * height (a * r) p := by
  rw [height, boost_depth hr, height]
  simp only [boost, div_div_eq_mul_div]
  ring

theorem boost_tube (hr : 0 < r) :
    boost r '' tube (a * r) (a * r) b ⊆ tube a a (r * b) := by
  rintro _ ⟨p, hp, rfl⟩
  simp only [tube, mem_ofPred_eq, boost_depth hr, boost_height hr]
  exact ⟨div_pos hp.1 hr, (div_lt_iff₀ hr).mpr hp.2.1, mul_pos hr hp.2.2.1,
    mul_lt_mul_of_pos_left hp.2.2.2 hr⟩

theorem boost_cone (hr : 0 < r) (a : ℝ) :
    boost r '' region (quad (a * r)⁻¹) = region (quad a⁻¹) := by
  rw [boost_region hr]
  congr 1
  funext x
  rw [Pi.smul_apply, smul_eq_mul, quad_apply, quad_apply, mul_inv_rev,
    ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

end UniqueCFT.Geometry.RayCut
end

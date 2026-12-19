module

public import StressTensor.IsingIII.RadialSpin.Odd.Basic
public import UniqueCFT.Conformal.Radial.PrimaryReflect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Invert one primary insertion against an arbitrary mode. The mode on
the other side is reflected but need not itself be primary. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Automatic

open UniqueCFT UniqueCFT.Radial UniqueCFT.Coupling QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d e : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {u v : Space μ} {x : Point 2}

private theorem reflected_inverse (hx : x ≠ 0) :
    (mirror x).motion (Kelvin.inv x) = -Kelvin.inv x := by
  have hm : (mirror x).motion x = -x := by
    rw [mirror_apply, show x ⬝ᵥ x = sqLength x from rfl,
      mul_div_cancel_right₀ _ (sqLength_pos hx).ne', two_smul, ← sub_sub, sub_self, zero_sub]
  rw [Kelvin.inv, mirror_smul, hm, smul_neg]

theorem far_inverse (hx : x ≠ 0) (hx' : radius x < 1/4) : 4 < radius (Kelvin.inv x) := by
  rw [Kelvin.radius_inv hx, ← one_div, lt_div_iff₀ (radius_pos_of_ne _ hx)]
  linarith only [hx']

private theorem inverse_pair (hu : Mode hcf.1 e u)
    (hv : UniqueCFT.Radial.Primary hμ hcf.1 d v) (hx : x ≠ 0) (hx' : radius x < 1/4) :
    ⟪place hμ hcf.1 (Kelvin.inv x) (1/4) (reflect hμ x u).val, place hμ hcf.1 0 (1/4) v.val⟫ =
      (1/4:ℝ)^e * ((sqLength x * (1/4))^d * ⟪u, fieldAt hμ hcf.1 d v x⟫) := by
  let r : ℝ := 1/4
  let s : ℝ := sqLength x * r
  have hr : 0 < r := by norm_num [r]
  have hs := mul_pos (sqLength_pos hx) hr
  have hsmall : s ≤ radius x / 2 := by
    rw [show s = sqLength x * (1/4) from rfl, ← radius_sq]
    nlinarith only [hx', radius_pos_of_ne _ hx]
  have hleft : r + radius 0 ≤ 1 := by norm_num [r, radius_is_norm]
  have hright : s + radius x ≤ 1 := by linarith only [hsmall, hx']
  have he : (sqLength x)⁻¹*s = r := inv_mul_cancel_left₀ (sqLength_pos hx).ne' _
  have hgap : r + 2*((sqLength x)⁻¹*s) ≤ radius (Kelvin.inv x - 0) := by
    rw [he, sub_zero]
    unfold r
    linarith only [far_inverse hx hx']
  have ht := project_invert hμ hcf hv hx hr hs hleft hright hsmall hgap u
  have ha : transmit hμ hcf.1 0 r u = r^e • u := by
    rw [transmit_concentric, hu _ (neg_nonneg.mpr (Real.log_nonpos hr.le (by norm_num [r]))),
      neg_neg, ← Real.rpow_def_of_pos hr]
  have hb : transmit hμ hcf.1 x s v = s^d • fieldAt hμ hcf.1 d v x := by
    rw [fieldAt_eq hμ hcf hv.mode hs hright, smul_inv_smul₀ (Real.rpow_pos_of_pos hs d).ne']
  rw [he, ha, hb, real_inner_smul_left u (s^d • fieldAt hμ hcf.1 d v x) (r^e),
    real_inner_smul_right u (fieldAt hμ hcf.1 d v x) (s^d),
    ← (reflectLp hμ x).inner_map_map, reflectLp_place, reflectLp_place, mirror_zero,
    reflected_inverse hx, reflect_val, reflectLp_twice,
    ← (shiftLp hμ (Kelvin.inv x)).inner_map_map, place_apply, place_apply, shiftLp_add,
    shiftLp_add, add_zero, add_neg_cancel] at ht
  exact ht.symm

/-- The exterior pairing with a primary at zero, using a fixed separated
radius and reflecting the arbitrary probe at the inverse point. -/
theorem reflected_pair (hu : Mode hcf.1 e u)
    (hv : UniqueCFT.Radial.Primary hμ hcf.1 d v) (hx : x ≠ 0) (hx' : radius x < 1/4) :
    ⟪insertAt hμ hcf.1 e (reflect hμ x u) (Kelvin.inv x) (1/4),
      insertAt hμ hcf.1 d v 0 (1/4)⟫ =
      sqLength x ^ d * ⟪u, fieldAt hμ hcf.1 d v x⟫ := by
  have hr : 0 < (1/4:ℝ) := by norm_num
  rw [insertAt, insertAt, real_inner_smul_left, real_inner_smul_right,
    inverse_pair hμ hcf hu hv hx hx', Real.mul_rpow (sqLength_pos hx).le hr.le,
    mul_left_comm ((1/4:ℝ)^d)⁻¹, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hr e).ne',
    mul_comm (sqLength x ^ d), mul_assoc, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hr d).ne']

end StressTensor.IsingIII.RadialSpin.Odd.Automatic
end

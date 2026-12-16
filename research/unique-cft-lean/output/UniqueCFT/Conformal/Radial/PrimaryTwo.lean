module

public import UniqueCFT.Conformal.Radial.FactorMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Pairing of two sufficiently separated primary representatives.
The matrix coefficient contains the reflection in the normal joining
the centers. For scalars this gives the exact two-point power. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Coupling MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (log)
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d r s : ℝ} {φ : TemperedField ≃ᵐ TemperedField}
    (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ)
    {x y : Point 2} {u v : Space μ}

private theorem nesting (hy : y ≠ 0) (hr : 0 < r)
    (h₁ : r ≤ radius y / 2) (h₂ : s ≤ radius y / 2) :
    2*((sqLength y)⁻¹*s) + radius (Kelvin.inv y) ≤ r⁻¹ := by
  have ha := radius_pos_of_ne y hy
  rw [← radius_sq,Kelvin.radius_inv hy]
  calc
    _ ≤ 2 * ((radius y ^ 2)⁻¹ * (radius y / 2)) + (radius y)⁻¹ := by
      gcongr
    _ = (radius y/2)⁻¹ := by field_simp; ring
    _ ≤ r⁻¹ := (inv_le_inv₀ (by positivity) hr).mpr h₁

private theorem primary_two_origin (hu : Primary hμ hcf.1 d u) (hv : Primary hμ hcf.1 d v)
    (hy : y ≠ 0) (hr : 0 < r) (hs : 0 < s)
    (h₁ : r ≤ radius y / 2) (h₂ : s ≤ radius y / 2) :
    ⟪place hμ hcf.1 0 r u.val,place hμ hcf.1 y s v.val⟫ =
      (r*((sqLength y)⁻¹*s))^d * ⟪u,reflect hμ y v⟫ := by
  obtain ⟨φ,he,hp,h⟩ := Kelvin.sample hμ hcf
  have hm : Kelvin.Reads μ Δ φ := h
  have hq := mul_pos (inv_pos.mpr (sqLength_pos hy)) hs
  have hz := nesting hy hr h₁ h₂
  have hf : pull hp (place hμ hcf.1 0 r u.val) = place hμ hcf.1 0 r⁻¹ u.val := by
    rw [place_apply,place_apply,shiftLp_zero,shiftLp_zero,pull_move hμ hcf.1 hp hm,
      pull_fixed hμ hp hm,Real.log_inv]
  have ho : place hμ hcf.1 0 r⁻¹ u.val ∈ localSpace μ
      (outsideAt (Kelvin.inv y) (2*((sqLength y)⁻¹*s))) := by
    have hh : 2*((sqLength y)⁻¹*s) + radius (Kelvin.inv y-0) ≤ r⁻¹ := by simpa using hz
    exact localSpace_mono μ (outsideAt_subset hh)
      (place_outside hμ hcf.1 0 (inv_pos.mpr hr) (below_outside μ u.property))
  rw [← (pull hp).inner_map_map,hf,real_inner_comm,Primary.invert_at hμ hcf hp hm he hv
    hy hs h₂ ho,real_inner_comm]
  have ha : (sqLength y)⁻¹*s + radius (Kelvin.inv y) ≤ r⁻¹ := by linarith only [hq,hz]
  have hb := Primary.outer_place hμ hcf hu hq ha (below_inside μ (reflect hμ y v).property)
  rw [outerPair_apply,Real.inv_rpow hr.le] at hb
  rw [Real.mul_rpow hr.le hq.le,mul_assoc]
  exact (mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hr d).ne' _).symm.trans (congrArg (r^d * ·) hb)

theorem primary_two (hu : Primary hμ hcf.1 d u) (hv : Primary hμ hcf.1 d v)
    (hr : 0 < r) (hs : 0 < s) (h₁ : r ≤ radius (y-x) / 2)
    (h₂ : s ≤ radius (y-x) / 2) :
    ⟪place hμ hcf.1 x r u.val,place hμ hcf.1 y s v.val⟫ =
      (r*((sqLength (y-x))⁻¹*s))^d * ⟪u,reflect hμ (y-x) v⟫ := by
  have hn : y-x ≠ 0 := by
    intro h
    rw [h,show radius (0:Point 2) = 0 by simp [radius]] at h₁
    linarith
  have he := primary_two_origin hμ hcf hu hv hn hr hs h₁ h₂
  rw [← (shiftLp hμ x).inner_map_map,place_apply,place_apply,shiftLp_add,shiftLp_add,
    add_zero,add_sub_cancel] at he
  exact he

theorem scalar_two (hu : Primary hμ hcf.1 d u) (hv : Primary hμ hcf.1 d v)
    (hw : ∀ y, reflect hμ y v = v) (hr : 0 < r) (hs : 0 < s)
    (h₁ : r ≤ radius (y-x) / 2) (h₂ : s ≤ radius (y-x) / 2) :
    ⟪place hμ hcf.1 x r u.val,place hμ hcf.1 y s v.val⟫ =
      (r*s)^d * (radius (y-x))^(-2*d) * ⟪u,v⟫ := by
  have hp : 0 < radius (y-x) := by linarith
  rw [primary_two hμ hcf hu hv hr hs h₁ h₂,hw,← radius_sq,
    show r*((radius (y-x)^2)⁻¹*s) = (r*s)*(radius (y-x)^2)⁻¹ by ring,
    Real.mul_rpow (mul_pos hr hs).le (by positivity),Real.inv_rpow (by positivity),
    ← Real.rpow_natCast_mul hp.le,← Real.rpow_neg hp.le]
  rw [show -((↑(2:ℕ) : ℝ)*d) = -2*d by push_cast; ring]

end UniqueCFT.Radial
end

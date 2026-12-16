module

public import UniqueCFT.Conformal.Radial.PrimaryReflect
public import UniqueCFT.Conformal.Radial.PrimaryTwo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The reproducing kernel of primary insertions in the unit sphere.
The orthogonal factor is an ordered product of two Householder reflections. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ)
    {x y : Point 2} {u v : Space μ}

private theorem scalar_cancel {r a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) (d : ℝ) :
    (r^d)⁻¹ * (((a*r)^d)⁻¹ * (r*(b⁻¹*r))^d) = (a*b)^(-d) := by
  rw [Real.rpow_neg (mul_pos ha hb).le,Real.mul_rpow ha.le hb.le,
    Real.mul_rpow ha.le hr.le,Real.mul_rpow hr.le (mul_pos (inv_pos.mpr hb) hr).le,
    Real.mul_rpow (inv_pos.mpr hb).le hr.le,Real.inv_rpow hb.le]
  have hp := Real.rpow_pos_of_pos hr d
  have hq := Real.rpow_pos_of_pos ha d
  have hs := Real.rpow_pos_of_pos hb d
  field_simp

private theorem inverted_far (hx : radius x < 1/4) (hy : radius y < 1/4) (hn : y ≠ 0) :
    1 < radius (Kelvin.inv y-x) := by
  have h := radius_triangle (Kelvin.inv y) x 0
  rw [sub_zero,sub_zero,Kelvin.radius_inv hn] at h
  have hb : 4 < (radius y)⁻¹ := by
    rw [← one_div,lt_div_iff₀ (radius_pos_of_ne y hn)]
    linarith
  linarith

theorem primary_kernel (hu : Primary hμ hcf.1 d u) (hv : Primary hμ hcf.1 d v)
    (hx : radius x < 1/4) (hy : radius y < 1/4) (hn : y ≠ 0) :
    ⟪fieldAt hμ hcf.1 d u x,fieldAt hμ hcf.1 d v y⟫ =
      (specialDenom x y)^(-d) *
        ⟪u,reflect hμ (Kelvin.inv y-x) (reflect hμ y v)⟫ := by
  let r : ℝ := 1/8
  let s := sqLength y * r
  have hr : 0 < r := by unfold r; norm_num
  have ha := sqLength_pos hn
  have hb := radius_pos_of_ne y hn
  have hs : 0 < s := mul_pos ha hr
  have hc : s ≤ radius y / 2 := by
    unfold s r
    rw [← radius_sq]
    nlinarith
  have he : (sqLength y)⁻¹*s = r := inv_mul_cancel_left₀ ha.ne' _
  have hz := inverted_far hx hy hn
  have hx' : r + radius x ≤ 1 := by unfold r; linarith
  have hy' : s + radius y ≤ 1 := by linarith
  have h₁ : r + 2*((sqLength y)⁻¹*s) ≤ radius (Kelvin.inv y-x) := by
    rw [he]
    unfold r
    linarith
  have h₂ : r ≤ radius (Kelvin.inv y-x) / 2 := by unfold r; linarith
  have hh := project_invert hμ hcf hv hn hr hs hx' hy' hc h₁ u
  rw [he,primary_two hμ hcf hu (Primary.reflect_primary hμ hv y) hr hr h₂ h₂] at hh
  have hz' : 0 < sqLength (Kelvin.inv y-x) := by rw [← radius_sq]; exact sq_pos_of_pos (by linarith)
  have hd : specialDenom x y = sqLength y * sqLength (Kelvin.inv y-x) := by
    rw [← radius_sq (Kelvin.inv y-x),radius_sub,radius_sq,Factor.distance hn]
    rw [specialDenom,specialDenom,dotProduct_comm y x,mul_comm (sqLength y)]
  rw [fieldAt_eq hμ hcf hu.mode hr hx',fieldAt_eq hμ hcf hv.mode hs hy',hd]
  let U := transmit hμ hcf.1 x r u
  let V := transmit hμ hcf.1 y s v
  refine (real_inner_smul_left U ((s^d)⁻¹ • V) (r^d)⁻¹).trans ?_
  refine (congrArg ((r^d)⁻¹ * ·) (real_inner_smul_right U V (s^d)⁻¹)).trans ?_
  unfold U V
  rw [hh,← mul_assoc ((s^d)⁻¹),← mul_assoc]
  exact congrArg (· * _) (scalar_cancel hr ha hz' d)

end UniqueCFT.Radial
end

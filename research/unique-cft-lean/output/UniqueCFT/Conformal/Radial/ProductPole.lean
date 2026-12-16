module

public import UniqueCFT.Conformal.Radial.ProductScale
public import UniqueCFT.Conformal.LowOrderInversion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Inverting one primary state: a localization bound for the whole
transformed variable, and the exact scalar weight for exterior
pairings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open MeasureTheory Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {φ : TemperedField ≃ᵐ TemperedField}
    (hp : MeasurePreserving φ μ.toMeasure μ.toMeasure) (h : Kelvin.Reads μ Δ φ)
    {y : Point 2} {x : Ambient μ}

theorem inv_ball_double (hy : y ≠ 0) (hr : 0 < r) (hs : r ≤ radius y/2)
    {z : Point 2} (hz : z ∈ insideAt y r) (hn : z ≠ 0) :
    Kelvin.inv z ∈ insideAt (Kelvin.inv y) (2*((sqLength y)⁻¹*r)) := by
  have ht := radius_triangle y z 0
  rw [sub_zero,sub_zero,radius_sub y z] at ht
  change radius (z-y) < r at hz
  have h₁ := radius_pos_of_ne y hy
  have h₂ := radius_pos_of_ne z hn
  have hh : radius y / 2 ≤ radius z := by linarith
  change radius (Kelvin.inv z - Kelvin.inv y) < 2*((sqLength y)⁻¹*r)
  rw [Kelvin.inv,Kelvin.inv,radius_sub_inversion hn hy,← radius_sq]
  apply lt_of_lt_of_le (div_lt_div_of_pos_right hz (mul_pos h₂ h₁))
  calc
    _ ≤ r / (radius y / 2 * radius y) :=
      div_le_div_of_nonneg_left hr.le (by positivity) (mul_le_mul_of_nonneg_right hh h₁.le)
    _ = _ := by field_simp

theorem Bounded.pull {φ : TemperedField → TemperedField}
    (hx : Bounded x) (hp : MeasurePreserving φ μ.toMeasure μ.toMeasure) :
    Bounded (Radial.pull hp x) := by
  obtain ⟨C,hC⟩ := hx
  refine ⟨C,?_⟩
  filter_upwards [pull_ae hp x,hp.quasiMeasurePreserving.ae hC] with ω he hω
  rw [he]
  exact hω

theorem Bounded.smul (hx : Bounded x) (t : ℝ) : Bounded (t • x) := by
  obtain ⟨C,hC⟩ := hx
  refine ⟨|t| * C,?_⟩
  filter_upwards [Lp.coeFn_smul t x,hC] with ω he hω
  rw [he,Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)

include h in
theorem inverted_inside (hy : y ≠ 0) (hr : 0 < r) (hs : r ≤ radius y/2)
    (u : scalarLevel hμ hcf) :
    radius y ^ 6 • pull hp (primaryState hμ hcf y u r) ∈
      localSpace μ (insideAt (Kelvin.inv y) (2*((sqLength y)⁻¹*r))) := by
  apply Submodule.smul_mem
  exact (h.local_record hμ hp (fun _ => inv_ball_double hy hr hs)).local_lp hp
    (primaryState_inside hμ hcf y u hr)

include h in
theorem inverted_pair (he : φ.symm = φ) (hy : y ≠ 0) (hr : 0 < r) (hs : r ≤ radius y/2)
    (u : scalarLevel hμ hcf)
    (hx : x ∈ localSpace μ (outsideAt (Kelvin.inv y) (2*((sqLength y)⁻¹*r)))) :
    ⟪radius y ^ 6 • pull hp (primaryState hμ hcf y u r),x⟫ =
      ⟪primaryState hμ hcf (Kelvin.inv y) u ((sqLength y)⁻¹*r),x⟫ := by
  have hh := Primary.invert_at hμ hcf hp h he (scalar_primary hμ hcf u) hy hr hs hx
  rw [scalar_fixed hμ hcf u y] at hh
  rw [primaryState,primaryState,map_smul,smul_smul]
  have hf : radius y ^ 6 * (r^3)⁻¹ = (((sqLength y)⁻¹*r)^3)⁻¹ := by
    rw [← radius_sq,mul_pow,inv_pow,mul_inv,inv_inv,← pow_mul]
  rw [hf]
  refine (real_inner_smul_left (pull hp (place hμ hcf.1 y r u.val.val.val)) x _).trans ?_
  rw [hh]
  exact (real_inner_smul_left (place hμ hcf.1 (Kelvin.inv y) ((sqLength y)⁻¹*r)
    u.val.val.val) x _).symm

end UniqueCFT.Radial
end

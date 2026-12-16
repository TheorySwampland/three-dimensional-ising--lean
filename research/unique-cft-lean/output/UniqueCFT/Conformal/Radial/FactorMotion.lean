module

public import UniqueCFT.Conformal.Radial.FactorAction
public import UniqueCFT.Conformal.Radial.Infinity
public import UniqueCFT.Conformal.Radial.MirrorPrimary
import Mathlib.Tactic.Linarith

/-! Spherical inversion applied to a placed state. The additional
special transformation in its source frame vanishes when tested
outside a controlled ball against a primary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Coupling MeasureTheory Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (log)
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d r : ℝ} {φ : TemperedField ≃ᵐ TemperedField}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    (hcf : IsConformalField μ Δ)
    (hp : MeasurePreserving φ μ.toMeasure μ.toMeasure) (h : Kelvin.Reads μ Δ φ)
    {y : Point 2} {x : Ambient μ} {u : Space μ}

theorem pull_twice (he : φ.symm = φ) (x : Ambient μ) : pull hp (pull hp x) = x := by
  rw [pull_comp]
  apply Lp.ext
  refine (pull_ae _ _).trans (Eventually.of_forall fun ω => ?_)
  exact congrArg x (show φ (φ ω) = ω by simpa only [he] using φ.symm_apply_apply ω)

include hμ h in
theorem pull_fixed (u : Space μ) : pull hp u.val = u.val := fixed hμ hp h u.property

include hμ h in
theorem pull_move (t : ℝ) (x : Ambient μ) :
    pull hp (move hs t x) = move hs (-t) (pull hp x) :=
  move_reverse hμ hs hp h t x

include hμ h in
theorem pull_outward (hx : x ∈ localSpace μ (inside 1)) :
    pull hp x ∈ localSpace μ (outside 1) := by
  refine (h.local_record hμ hp (U := inside 1) (V := outside 1) ?_).local_lp hp hx
  intro y hy hn
  change 1 < radius (Kelvin.inv y)
  rw [Kelvin.radius_inv hn]
  exact (one_lt_inv₀ (radius_pos_of_ne y hn)).mpr hy

include hμ h in
theorem pull_inward (hx : x ∈ localSpace μ (outside 2)) :
    pull hp x ∈ localSpace μ (inside (1/2)) := by
  refine (h.local_record hμ hp (U := outside 2) (V := inside (1/2)) ?_).local_lp hp hx
  intro y hy hn
  change radius (Kelvin.inv y) < 1/2
  rw [Kelvin.radius_inv hn,one_div]
  exact (inv_lt_inv₀ (radius_pos_of_ne y hn) zero_lt_two).mpr hy

include h in
theorem pull_place (hy : y ≠ 0) (hr : 0 < r) (x : Ambient μ) :
    pull hp (place hμ hs y r x) =
      place hμ hs (Kelvin.inv y) ((sqLength y)⁻¹*r)
        (reflectLp hμ y (pull hp (shiftLp hμ (r • Kelvin.inv y) (pull hp x)))) := by
  have he : shiftLp hμ (Kelvin.inv y) (move hs (log r) (pull hp x)) =
      move hs (log r) (shiftLp hμ (r • Kelvin.inv y) (pull hp x)) := by
    rw [move_shift,Real.exp_neg,Real.exp_log hr,inv_smul_smul₀ hr.ne']
  rw [place_apply,factor_action hμ hs hp h hy,pull_move hμ hs hp h,neg_neg,he,
    pull_move hμ hs hp h,reflectLp_move,place_move hμ hs
      (inv_pos.mpr (sqLength_pos hy)) hr]

include h in
theorem Primary.special (he : φ.symm = φ) (hu : Primary hμ hcf.1 d u)
    (hy : radius y ≤ 1/2) (hx : x ∈ localSpace μ (outside 2)) :
    ⟪pull hp (shiftLp hμ y (pull hp u.val)),x⟫ = ⟪u.val,x⟫ := by
  have hv := pull_inward hμ hp h hx
  have hb : 1/2 + radius (-y) ≤ 1 := by
    rw [show radius (-y) = radius y by simp [radius]]
    linarith
  have hh := Primary.outer_shift hμ hcf hu (by norm_num) hb hv
  rw [outerPair_apply,outerPair_apply,Real.one_rpow,one_mul,one_mul,place_apply,
    Real.log_one,neg_zero,move_zero,shiftLp_zero] at hh
  rw [pull_fixed hμ hp h,← (pull hp).inner_map_map,pull_twice hp he,
    ← (shiftLp hμ (-y)).inner_map_map,shiftLp_add,neg_add_cancel,shiftLp_zero,hh]
  rw [← (pull hp).inner_map_map u.val x,pull_fixed hμ hp h]

theorem unplace_double (hr : 0 < r) (hx : x ∈ localSpace μ (outsideAt y (2*r))) :
    unplace hμ hs y r x ∈ localSpace μ (outside 2) := by
  refine localSpace_mono μ ?_ (unplace_local hμ hs y hr hx)
  rintro _ ⟨z,hz,rfl⟩
  change 2 < radius (r⁻¹ • (z-y))
  rw [radius_scale (inv_pos.mpr hr),lt_inv_mul_iff₀ hr,mul_comm]
  exact hz

include h in
theorem Primary.invert_at (he : φ.symm = φ) (hu : Primary hμ hcf.1 d u)
    (hy : y ≠ 0) (hr : 0 < r) (hs : r ≤ radius y / 2)
    (hx : x ∈ localSpace μ (outsideAt (Kelvin.inv y) (2*((sqLength y)⁻¹*r)))) :
    ⟪pull hp (place hμ hcf.1 y r u.val),x⟫ =
      ⟪place hμ hcf.1 (Kelvin.inv y) ((sqLength y)⁻¹*r) (reflect hμ y u).val,x⟫ := by
  have hz : radius (r • Kelvin.inv y) ≤ 1/2 := by
    rw [radius_scale hr,Kelvin.radius_inv hy,← div_eq_mul_inv,div_le_iff₀ (radius_pos_of_ne y hy)]
    linarith
  have hb := mul_pos (inv_pos.mpr (sqLength_pos hy)) hr
  let U := unplace hμ hcf.1 (Kelvin.inv y) ((sqLength y)⁻¹*r)
  rw [pull_place hμ hcf.1 hp h hy hr,reflect_val,← U.inner_map_map,← U.inner_map_map _ x]
  unfold U
  rw [unplace_place,unplace_place,← (reflectLp hμ y).inner_map_map,
    ← (reflectLp hμ y).inner_map_map _ (unplace hμ hcf.1 _ _ x),
    reflectLp_twice,reflectLp_twice]
  exact Primary.special hμ hcf hp h he hu hz
    (reflectLp_outside hμ y (unplace_double hμ hcf.1 hb hx))

end UniqueCFT.Radial
end

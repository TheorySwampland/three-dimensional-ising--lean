module

public import UniqueCFT.Conformal.Radial.PrimaryPair
import Mathlib.Tactic.Linarith

/-! The functional at infinity of a primary state. It can be computed on
any round sphere surrounding a local observable. Its translation invariance
follows from a finite-radius identity, without taking a limit at infinity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTInfra.Foundation Coupling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d r R : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ)
    {c : Point 2} {u : Space μ} {x : Ambient μ}

def outerPair (d : ℝ) (u : Space μ) (R : ℝ) : Ambient μ →L[ℝ] ℝ :=
  R^d • innerSL ℝ (place hμ hs 0 R u.val)

theorem outerPair_apply (d : ℝ) (u : Space μ) (R : ℝ) (x : Ambient μ) :
    outerPair hμ hs d u R x = R^d * ⟪place hμ hs 0 R u.val,x⟫ := rfl

theorem outerPair_norm (d : ℝ) (u : Space μ) (hR : 0 < R) :
    ‖outerPair hμ hs d u R‖ = R^d * ‖u‖ := by
  rw [outerPair,norm_smul,innerSL_apply_norm,LinearIsometry.norm_map,Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hR d)]
  rfl

theorem Primary.outer_place (hu : Primary hμ hcf.1 d u) (hr : 0 < r)
    (hc : r + radius c ≤ R) (hx : x ∈ localSpace μ (inside 1)) :
    outerPair hμ hcf.1 d u R (place hμ hcf.1 c r x) =
      r^d * ⟪u.val,x⟫ := by
  have hR : 0 < R := lt_of_lt_of_le (add_pos_of_pos_of_nonneg hr (Real.sqrt_nonneg _)) hc
  have hb : r/R + radius (R⁻¹ • c) ≤ 1 := by
    rw [radius_scale (inv_pos.mpr hR),inv_mul_eq_div,← add_div]
    exact (div_le_one hR).mpr hc
  have he := Primary.place_pair hμ hcf hu (div_pos hr hR) hb hx
  rw [← (place hμ hcf.1 0 R).inner_map_map,
    place_comp hμ hcf.1 hR (div_pos hr hR),smul_inv_smul₀ hR.ne',zero_add,
    mul_div_cancel₀ r hR.ne'] at he
  rw [outerPair_apply,he,Real.div_rpow hr.le hR.le,← mul_assoc,
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos hR d).ne']

theorem Primary.outer_local (hu : Primary hμ hcf.1 d u) (hr : 0 < r)
    (hc : r + radius c ≤ R) (hx : x ∈ localSpace μ (insideAt c r)) :
    outerPair hμ hcf.1 d u R x = r^d * ⟪place hμ hcf.1 c r u.val,x⟫ := by
  have h := Primary.outer_place hμ hcf hu hr hc (unplace_inside hμ hcf.1 hr hx)
  rw [place_unplace,← (place hμ hcf.1 c r).inner_map_map,place_unplace] at h
  exact h

theorem Primary.outer_radius (hu : Primary hμ hcf.1 d u) (hr : 0 < r)
    (hb : r ≤ R) (hx : x ∈ localSpace μ (inside r)) :
    outerPair hμ hcf.1 d u R x = outerPair hμ hcf.1 d u r x :=
  Primary.outer_local hμ hcf hu hr (c := 0) (by simpa [radius_is_norm] using hb)
    (by simpa using hx)

theorem Primary.outer_shift (hu : Primary hμ hcf.1 d u) (hr : 0 < r)
    (hc : r + radius c ≤ R) (hx : x ∈ localSpace μ (inside r)) :
    outerPair hμ hcf.1 d u R (shiftLp hμ c x) = outerPair hμ hcf.1 d u R x := by
  have hb : r ≤ R := (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hc
  have h := Primary.outer_place hμ hcf hu hr hc
    (unplace_inside hμ hcf.1 hr (c := 0) (x := x) (by simpa using hx))
  have he := Primary.outer_place hμ hcf hu hr (R := R) (c := 0)
    (by simpa [radius_is_norm] using hb)
    (unplace_inside hμ hcf.1 hr (c := 0) (x := x) (by simpa using hx))
  rw [place_unplace] at he
  refine Eq.trans ?_ (h.trans he.symm)
  have he' := congrArg (shiftLp hμ c) (place_unplace hμ hcf.1 0 r x)
  rw [place_apply,shiftLp_zero] at he'
  exact congrArg _ he'.symm

end UniqueCFT.Radial
end

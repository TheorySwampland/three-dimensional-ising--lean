module

public import UniqueCFT.Selection.PotentialWedge
import Mathlib.Tactic.Linarith

/-! The angular price in the moving derivative can be paid with a
fixed multiple of the equal-angle work and a multiple of p times
the small-angle cap integral. The remaining error has the original
aperture exponent. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Set Filter Real

variable {P : AngularProfile} {ε t c q r K L D J X Y : ℝ}
  {W E : MotionPoint → ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
  {ϑ Z : Ω → ℝ}

/-- The diameter of the entire aperture range is fixed before the
moving path is selected. -/
theorem chargeFactor.le_power (c : ℝ) (hε : ε ∈ Ioc 0 P.η)
    (hq : P.p ≤ q) (hsmall : P.η ^ q ≤ P.p) :
    chargeFactor P.p c q ε ≤ (4 / c ^ 2 + 1) * P.p := by
  have he := (rpow_le_rpow hε.1.le hε.2 (P.density.pos.le.trans hq)).trans hsmall
  unfold chargeFactor
  rw [add_mul, one_mul, div_mul_eq_mul_div]
  exact add_le_add le_rfl he

/-- Pointwise in aperture and time, reduce the angular price to
nonnegative reference bounds X and Y. The fixed-angle wedge bound is
used only almost everywhere in the normalized angular coordinate. -/
theorem AngularProfile.penalty_of_wedge (P : AngularProfile)
    (hp : P.p ≤ 1 / 2) (hq : P.p ≤ q) (hsmall : P.η ^ q ≤ P.p)
    (hc : 0 < c) (hc' : c ≤ 1) (hε : ε ∈ Ioc 0 P.η) (hK : 0 ≤ K) (hY : 0 ≤ Y)
    (hw : Integrable (workWeight P.α P.p t W) (motionLaw P.a P.b))
    (he : Integrable (workWeight P.α P.p t E) (motionLaw P.a P.b))
    (hu : ∀ᵐ z ∂motionLaw P.a P.b, angleJump (P.U (logRadii z.2)) (ε * z.1) ≤ 8 * W z + E z)
    (hϑ : Measurable ϑ) (hZ : Measurable Z)
    (hn : ∀ᵐ z ∂μ, 0 < ϑ z ∧ 0 ≤ Z z)
    (hi : Integrable (fun z => capWeight P.p ε (ϑ z) * Z z) μ)
    (hs : ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) 1), angleSlice P.α P.a P.b t E u ≤
      L * ε ^ r * (1 + J) + K * ∫ z, capCharge c q ε u (ϑ z) * Z z ∂μ)
    (hx : workAverage P.α P.a P.b P.p t W ≤ D * X)
    (hy : (∫ z, capWeight P.p ε (ϑ z) * Z z ∂μ) ≤ Y) :
    P.penalty ε t ≤ (jumpConstant * 8 * D) * X +
      (jumpConstant * K * (4 / c ^ 2 + 1)) * P.p * Y +
      (jumpConstant * L) * ε ^ r * (1 + J) := by
  have ht := P.bounds.transport_of_wedge P.kernel P.density.pos hp hq hc hc' hε hK
    hw he hu hϑ hZ hn hi hs
  have hcharge : 0 ≤ chargeFactor P.p c q ε := by
    have he := hε.1
    have hp₀ := P.density.pos
    unfold chargeFactor
    positivity
  have hbound := (mul_le_mul_of_nonneg_left hy hcharge).trans
    (mul_le_mul_of_nonneg_right (chargeFactor.le_power c hε hq hsmall) hY)
  refine ht.trans ?_
  linarith only [mul_le_mul_of_nonneg_left hx jumpConstant_pos.le,
    mul_le_mul_of_nonneg_left hbound (mul_nonneg jumpConstant_pos.le hK)]

end UniqueCFT.Selection
end

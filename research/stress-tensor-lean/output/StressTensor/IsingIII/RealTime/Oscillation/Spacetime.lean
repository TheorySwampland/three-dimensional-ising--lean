module

public import StressTensor.IsingIII.RealTime.Oscillation.Main
public import StressTensor.IsingIII.RealTime.Oscillation.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integration of the energy transfer estimate in both spatial directions.
The time derivative order affects a fixed Schwartz seminorm, with all
dependence on the two frequency indices displayed separately. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Oscillation

open MeasureTheory Filter
open scoped ContDiff InnerProductSpace
open QFTInfra.Foundation UniqueCFT.Diamond UniqueCFT.Diamond.Domain.Magnetic
open Plane (Place)
open scoped SchwartzMap
open UniqueCFT.GNS.Spectrum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {K : ℝ}

def decayCost (N : ℕ) : ℝ := 6 ^ N * volumeCost

theorem decayCost_nonneg (N : ℕ) : 0 ≤ decayCost N :=
  mul_nonneg (by positivity) volumeCost_nonneg

omit [CompleteSpace E] in
theorem bound_nonneg {A : Place → E →L[ℂ] E} (hb : ∀ y, ‖A y‖ ≤ K) : 0 ≤ K :=
  (norm_nonneg _).trans (hb 0)

theorem slice_block (hU : PositiveSpectrum U) (i l N : ℕ) (A : Place → E →L[ℂ] E)
    (hb : ∀ y, ‖A y‖ ≤ K) (f : 𝓢(Point 2, ℂ)) (x z : E) (y : Place) :
    ‖∫ t, f (Plane.join t y) *
      ⟪U.U (-t) (Band.proj U i x), A y (U.U (-t) (Band.proj U l z))⟫_ℂ‖ ≤
      6 ^ N * (∫ t, majorant N f y t) * K / Schur.gap i l ^ N *
        ‖Band.proj U i x‖ * ‖Band.proj U l z‖ := by
  refine (block_bound hU i l N (A y) x z (slice_smooth f y)
    (integrable_majorant N f y) (slice_bound N f y)).trans ?_
  have hB : 0 ≤ ∫ t, majorant N f y t := integral_nonneg fun t => majorant_nonneg N f y t
  have hg := Schur.gap_pos i l
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hb y) (by positivity))
      (by positivity)) (norm_nonneg _)) (norm_nonneg _)

theorem spacetime_bound (hU : PositiveSpectrum U) (i l N : ℕ) (A : Place → E →L[ℂ] E)
    (hb : ∀ y, ‖A y‖ ≤ K) (f : 𝓢(Point 2, ℂ)) (x z : E) :
    ‖∫ y, ∫ t, f (Plane.join t y) *
      ⟪U.U (-t) (Band.proj U i x), A y (U.U (-t) (Band.proj U l z))⟫_ℂ‖ ≤
      decayCost N * testSize N f * K / Schur.gap i l ^ N *
        ‖Band.proj U i x‖ * ‖Band.proj U l z‖ := by
  have hi := (((((integrable_majorant_outer N f).const_mul (6 ^ N)).mul_const K).div_const
    (Schur.gap i l ^ N)).mul_const ‖Band.proj U i x‖).mul_const ‖Band.proj U l z‖
  refine (norm_integral_le_of_norm_le hi
    (Eventually.of_forall (slice_block hU i l N A hb f x z))).trans_eq ?_
  simp only [integral_mul_const, integral_div, integral_const_mul, integral_majorant, decayCost]
  ring

theorem spacetime_growth (hU : PositiveSpectrum U) (i l N : ℕ) (A : Place → E →L[ℂ] E)
    (hb : ∀ y, ‖A y‖ ≤ K * Schur.growth i l) (f : 𝓢(Point 2, ℂ)) (x z : E) :
    ‖∫ y, ∫ t, f (Plane.join t y) *
      ⟪U.U (-t) (Band.proj U i x), A y (U.U (-t) (Band.proj U l z))⟫_ℂ‖ ≤
      decayCost N * testSize N f * K * Schur.growth i l / Schur.gap i l ^ N *
        ‖Band.proj U i x‖ * ‖Band.proj U l z‖ := by
  rw [mul_assoc _ K (Schur.growth i l)]
  exact spacetime_bound hU i l N A hb f x z

end StressTensor.IsingIII.RealTime.Oscillation
end

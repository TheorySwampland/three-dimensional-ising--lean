module

public import UniqueCFT.Selection.PotentialProfile
public import UniqueCFT.Selection.PotentialLaw
public import UniqueCFT.Selection.Loop.Kernel
import Mathlib.Tactic.Linarith

/-! At one fixed angle the radius test can be performed before the time
convolution. This is the order obtained from the one-sided loop bound.
The common product integral also equals the tested mean of the two
independent log-radius labels after convolution. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set
open scoped Topology ENNReal

/-- The physical label measure before adjoining any time or angular law. -/
def labelLaw (a b : ℝ) (χ : ℝ × ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (labelSquare a b).withDensity (fun z => ENNReal.ofReal (χ z))

/-- The fixed-label density inserted into the reference table. -/
def weightedTable (α a b : ℝ) (χ F : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ z, χ z.1 * (timeKernel α (z.2 - t) * F (logRadii z)) ∂radiusLaw a b

/-- At a fixed physical angle, first test both radii, then smooth in time. -/
def fixedAngle (α a b : ℝ) (χ : ℝ × ℝ → ℝ) (U : ℝ × ℝ → ℝ → ℝ) (t β : ℝ) : ℝ :=
  Loop.smooth α (fun s => ∫ z, U (s + z.1, s + z.2) β ∂labelLaw a b χ) t

variable {U : ℝ × ℝ → ℝ → ℝ} {F χ : ℝ × ℝ → ℝ} {α a b η C B : ℝ} {d : ℕ}

/-- A normalized nonnegative label density defines a probability law. -/
theorem LabelTest.probability (h : LabelTest χ a b B) (hn : ∀ᵐ z ∂labelSquare a b, 0 ≤ χ z) :
    IsProbabilityMeasure (labelLaw a b χ) := by
  constructor
  rw [labelLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.integrable hn, h.mass, ENNReal.ofReal_one]

theorem RadiusData.weighted (h : RadiusData α a b F) (hα : 0 < α)
    (hc : LabelTest χ a b B) (t : ℝ) :
    Integrable (fun z => χ z.1 * (timeKernel α (z.2 - t) * F (logRadii z))) (radiusLaw a b) :=
  (h.center hα t).integrable.bdd_mul (hc.measurable.comp measurable_fst).aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs, Function.comp_apply] using hc.bound_prod (volume : Measure ℝ)
      : ∀ᵐ z ∂radiusLaw a b, ‖(χ ∘ Prod.fst) z‖ ≤ B)

/-- Time first, then the bounded density on the square. -/
theorem RadiusData.weighted_square (h : RadiusData α a b F) (hα : 0 < α)
    (hc : LabelTest χ a b B) (t : ℝ) :
    weightedTable α a b χ F t = ∫ z, χ z * radiusAverage α F t z ∂labelSquare a b := by
  have := labelSquare.probability hc.width
  have hi := h.weighted hα hc t
  unfold radiusLaw observationLaw at hi
  unfold weightedTable radiusLaw observationLaw
  rw [integral_prod _ hi]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  simp only [logRadii, radiusAverage, integral_const_mul]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun u => by simp only [timeKernel, abs_sub_comm u t]

/-- The unweighted table is precisely the reference square mean. -/
theorem RadiusData.mean (h : RadiusData α a b F) (hα : 0 < α) (hab : a < b) (t : ℝ) :
    radiusTable α a b F t = ∫ z, radiusAverage α F t z ∂labelSquare a b := by
  have := labelSquare.probability hab
  have hc : LabelTest (fun _ => 1) a b 1 :=
    ⟨hab, zero_le_one, measurable_const, by simp, Eventually.of_forall fun _ => by simp⟩
  simpa only [weightedTable, radiusTable, one_mul] using h.weighted_square hα hc t

/-- The same product integral with the radius probability law taken first. -/
theorem RadiusData.weighted_smooth (h : RadiusData α a b F) (hα : 0 < α)
    (hc : LabelTest χ a b B) (hn : ∀ᵐ z ∂labelSquare a b, 0 ≤ χ z) (t : ℝ) :
    weightedTable α a b χ F t =
      Loop.smooth α (fun s => ∫ z, F (s + z.1, s + z.2) ∂labelLaw a b χ) t := by
  have := labelSquare.probability hc.width
  have hi := h.weighted hα hc t
  unfold radiusLaw observationLaw at hi
  unfold weightedTable radiusLaw observationLaw
  rw [integral_prod_symm _ hi, Loop.smooth_eq, timeAverage]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  simp only [id_eq]
  rw [labelLaw, integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hn] with z hz
  simp only [logRadii, ENNReal.toReal_ofReal hz, smul_eq_mul, timeKernel, abs_sub_comm u t]
  ring

/-- Fixing an angle preserves the raw polynomial bounds. -/
theorem AngularBounds.fixed (h : AngularBounds U a b η C d)
    {β : ℝ} (hβ : β ∈ Ioc 0 η) :
    RadiusGrowth (fun z => U z β) a b C d :=
  ⟨h.width, h.nonneg, h.measurable.comp (measurable_id'.prodMk measurable_const),
    h.bound.mono fun _ hz => hz _ hβ⟩

/-- Monotonicity in the physical angle passes to the one-sided loop
reading after both the radius test and the time smoothing. -/
theorem AngularBounds.fixed_mono (h : AngularBounds U a b η C d) (hα : 0 < α)
    (hc : LabelTest χ a b B) (hn : ∀ᵐ z ∂labelSquare a b, 0 ≤ χ z) (t : ℝ) :
    MonotoneOn (fixedAngle α a b χ U t) (Ioc 0 η) := by
  intro β hβ γ hγ hle
  have hi := (h.fixed hβ).data hα
  have hj := (h.fixed hγ).data hα
  unfold fixedAngle
  rw [← hi.weighted_smooth hα hc hn, ← hj.weighted_smooth hα hc hn]
  apply integral_mono_ae (hi.weighted hα hc t) (hj.weighted hα hc t)
  have hp : ∀ᵐ z ∂radiusLaw a b, 0 ≤ χ z.1 := Measure.quasiMeasurePreserving_fst.ae hn
  filter_upwards [hp, h.mono] with z hz hz'
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hz' hβ hγ hle) (timeKernel_nonneg hα _)) hz

end UniqueCFT.Selection
end

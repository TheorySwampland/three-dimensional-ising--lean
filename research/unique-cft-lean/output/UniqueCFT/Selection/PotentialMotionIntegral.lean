module

public import UniqueCFT.Selection.PotentialVariation
public import UniqueCFT.Selection.PotentialRaw
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Hold the absolute angle argument fixed while moving the angular
density. The normalized power singularity and the raw reading form a
single integrable background after time weighting. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set
open scoped Topology Interval

/-- Normalized angle coordinate, two log-radius labels, and log-time. -/
abbrev MotionPoint := ℝ × ((ℝ × ℝ) × ℝ)

/-- Base reference law for computing the directional derivative. -/
def motionLaw (a b : ℝ) : Measure MotionPoint :=
  (volume.restrict (Ioc (0 : ℝ) 1)).prod (radiusLaw a b)

/-- Singular angular factor and the raw observation at the fixed reference angle. -/
def motionBase (p ε : ℝ) (U : ℝ × ℝ → ℝ → ℝ) (z : MotionPoint) : ℝ :=
  angularBase p z.1 * U (logRadii z.2) (ε * z.1)

/-- Relative angular density motion with speed v. -/
def motionIntegral (α a b p v ε : ℝ) (U : ℝ × ℝ → ℝ → ℝ) (t h : ℝ) : ℝ :=
  ∫ z, movingWeight α p v t (fun w : MotionPoint => w.2.2) Prod.fst
    (motionBase p ε U) h z ∂motionLaw a b

/-- Work versus table density at a fixed aperture. This term is
subtracted from the time derivative when the aperture shrinks. -/
def angularPenalty (α a b p ε : ℝ) (U : ℝ × ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ z, (workDensity p z.1 - powerDensity p z.1) *
    (timeKernel α (z.2.2 - t) * U (logRadii z.2) (ε * z.1)) ∂motionLaw a b

variable {U : ℝ × ℝ → ℝ → ℝ} {p v ε α a b t h η C : ℝ} {d : ℕ}

theorem motionLaw.angle (a b : ℝ) : ∀ᵐ z ∂motionLaw a b, z.1 ∈ Ioc (0 : ℝ) 1 :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)

theorem motionBase.measurable (p ε : ℝ) (hU : Measurable (Function.uncurry U)) :
    Measurable (motionBase p ε U) := by
  have hb : Measurable (angularBase p) := by unfold angularBase; fun_prop
  exact (hb.comp measurable_fst).mul (hU.comp
    ((measurable_logRadii.comp measurable_snd).prodMk (measurable_const.mul measurable_fst)))

/-- The singular factor is integrable for every positive exponent.
The time envelope is allowed to grow polynomially. -/
theorem AngularBounds.motion_base (hU : AngularBounds U a b η C d)
    (hp : 0 < p) (hα : 0 < α) (hε : ε ∈ Ioc 0 η) (t : ℝ) :
    Integrable (fun z => timeKernel α (z.2.2 - t) * motionBase p ε U z) (motionLaw a b) := by
  have := labelSquare.probability hU.width
  have hi : Integrable (fun x => |angularBase p x|) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (((intervalIntegral.intervalIntegrable_rpow'
        (by linarith only [hp] : -1 < p - 1)).const_mul (angleMass p)⁻¹).abs)
  have hw : Integrable (fun z => C * (1 + |t|) ^ d * weightedKernel α d (z.2 - t))
      (radiusLaw a b) :=
    ((weightedKernel_translate hα d t).comp_snd (labelSquare a b)).const_mul _
  apply (hi.mul_prod hw).mono'
  · exact (((continuous_timeKernel α).measurable.comp
      ((measurable_snd.comp measurable_snd).sub measurable_const)).mul
        (motionBase.measurable p ε hU.measurable)).aestronglyMeasurable
  · have hu : ∀ᵐ z ∂motionLaw a b, ∀ w ∈ Ioc 0 η,
        |U (logRadii z.2) w| ≤ C * (1 + |z.2.2|) ^ d :=
      Measure.quasiMeasurePreserving_snd.ae hU.bound
    filter_upwards [motionLaw.angle a b, hu] with z hz hz'
    have hβ : ε * z.1 ∈ Ioc 0 η := ⟨mul_pos hε.1 hz.1,
      (mul_le_of_le_one_right hε.1.le hz.2).trans hε.2⟩
    have hf := (hz' _ hβ).trans
      (mul_le_mul_of_nonneg_left (polynomial_shift d z.2.2 t) hU.nonneg)
    simp only [Real.norm_eq_abs, motionBase, abs_mul,
      abs_of_nonneg (timeKernel_nonneg hα _)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf (abs_nonneg _))
      (timeKernel_nonneg hα _)).trans_eq ?_
    unfold weightedKernel
    ring

/-- Equality of the fixed-domain integral and the actual moving table,
for arbitrary sufficiently small changes of the log-aperture. -/
theorem AngularBounds.motion_eq (hU : AngularBounds U a b η C d)
    (hp : 0 < p) (hα : 0 < α) (hε : ε ∈ Ioc 0 η)
    (hh : h ∈ Icc (-1 : ℝ) 1) (hv : 3 / 4 ≤ Real.exp (v * h)) (t : ℝ) :
    motionIntegral α a b p v ε U t h =
      radiusTable α a b (angularAt (powerDensity p) U (ε * Real.exp (-(v * h)))) (t + h) := by
  have := labelSquare.probability hU.width
  have : SFinite (radiusLaw a b) := by unfold radiusLaw observationLaw; infer_instance
  have hi := movingWeight.integrable hα
    (show Measurable (fun w : MotionPoint => w.2.2) from measurable_snd.comp measurable_snd)
    measurable_fst (motionBase.measurable p ε hU.measurable)
    ((motionLaw.angle a b).mono fun _ hx => Ioc_subset_Icc_self hx)
    (hU.motion_base hp hα hε t) p v hh
  unfold motionLaw at hi
  unfold motionIntegral motionLaw
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  simp only [movingWeight, motionBase, angularAt, angleAverage.rescale _ _ _ _ _ hv,
    intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => by ring

/-- The weighted change of density has the expected derivative, with
the time kernel evaluated at the initial time center. -/
theorem AngularBounds.motion_derivative (hU : AngularBounds U a b η C d)
    (hp : 0 < p) (hα : 0 < α) (hε : ε ∈ Ioc 0 η) (t v : ℝ) :
    HasDerivAt (fun h => motionIntegral α a b p v ε U t h -
      motionIntegral α a b p 0 ε U t h) (-v * angularPenalty α a b p ε U t) 0 := by
  have hd := movingWeight.difference_derivative hα
    (show Measurable (fun w : MotionPoint => w.2.2) from measurable_snd.comp measurable_snd)
    measurable_fst (motionBase.measurable p ε hU.measurable)
    ((motionLaw.angle a b).mono fun _ hx => Ioc_subset_Icc_self hx)
    (hU.motion_base hp hα hε t) p v
  unfold angularPenalty
  rw [← integral_const_mul]
  refine hd.congr_deriv ?_
  apply integral_congr_ae
  filter_upwards [motionLaw.angle a b] with z hz
  unfold motionBase
  have he := angularBase.zero_rate p v hz.1
  linear_combination (timeKernel α (z.2.2 - t) * U (logRadii z.2) (ε * z.1)) * he

end UniqueCFT.Selection
end

module

public import UniqueCFT.Lattice.Inner.Profile
public import UniqueCFT.Lattice.FiniteArm.Envelope
public import UniqueCFT.Selection.Inner.Polygon.Compare

/-! Time averages of the finite-length residual profiles. These are
defined directly on the plane law. Their estimates use no limiting
field and no assumption on the polygon comparison. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Loop QFTModel.Ising3D

/-- Instantaneous residual of a masked straight arm in logarithmic time. -/
def residual (ν : CriticalState) (w : ℝ → ℝ) (v t : ℝ) :=
  profileRemainder (planeEntropy ν) (exp t) w v

/-- Time-averaged derivative at relative length v. -/
def residualMean (ν : CriticalState) (α : ℝ) (w : ℝ → ℝ) (t v : ℝ) :=
  smooth α (residual ν w v) t

variable (ν : CriticalState) {α v d : ℝ} {w f g : ℝ → ℝ}

theorem horizontal_angle (hw : AngleTest w) : Horizontal (angleMask w) 1 :=
  ⟨hw.mask, fun _ _ => angleMask_add _ _⟩

theorem residual_bounds (hw : AngleTest w) (hv : 0 ≤ v) (t : ℝ) :
    residual ν w v t ∈ Icc 0 (cutSlope ν (angleMask w) t) :=
  profileRemainder_bounds (planeStripEntropy ν) (planeEntropy_horizontalFlip ν)
    (exp_pos _) hw hv

theorem residual_weighted (hα : 0 < α) (hw : AngleTest w) (hv : 0 ≤ v) (t : ℝ) :
    Weighted α (residual ν w v) t :=
  weighted_of_straight ν hα
    (measurable_profileRemainder (planeStripEntropy ν) continuous_exp.measurable
      measurable_const hw.measurable) (fun s => ⟨(residual_bounds ν hw hv s).1,
    (residual_bounds ν hw hv s).2.trans ((horizontal_angle hw).slope_bounds ν s).2⟩) t

theorem residualMean_nonneg (hα : 0 < α) (hw : AngleTest w) (hv : 0 ≤ v) (t : ℝ) :
    0 ≤ residualMean ν α w t v :=
  smooth_nonneg hα (fun s => (residual_bounds ν hw hv s).1) t

theorem residualMean_le (hα : 0 < α) (hw : AngleTest w) (hv : 0 ≤ v) (t : ℝ) :
    residualMean ν α w t v ≤ cutReading ν α (angleMask w) t :=
  integral_mono (residual_weighted ν hα hw hv t) ((horizontal_angle hw).slope_weighted ν hα t)
    fun s => mul_le_mul_of_nonneg_left (residual_bounds ν hw hv _).2 (timeKernel_nonneg hα s)

theorem residualMean_antitone (hα : 0 < α) (hw : AngleTest w) (t : ℝ) :
    AntitoneOn (residualMean ν α w t) (Ici 0) := by
  intro x hx y hy hxy
  refine integral_mono (residual_weighted ν hα hw hy t) (residual_weighted ν hα hw hx t)
    fun s => mul_le_mul_of_nonneg_left ?_ (timeKernel_nonneg hα s)
  exact profileRemainder_antitone (planeStripEntropy ν) (planeEntropy_horizontalFlip ν)
    (exp_pos _) hw.mask hx hy hxy

theorem residualMean_compare (hα : 0 < α) (hw : AngleTest w) (hf : AngleTest f)
    (hg : AngleTest g) (hle : ∀ θ ∈ Ioo 0 (π/2), w θ ≤ f θ + d * g θ)
    (hv : 0 ≤ v) (t : ℝ) :
    residualMean ν α w t v ≤ residualMean ν α f t v + d * residualMean ν α g t v := by
  have hi := residual_weighted ν hα hf hv t
  have hj := (residual_weighted ν hα hg hv t).const_mul d
  unfold residualMean smooth
  rw [← integral_const_mul, ← integral_add hi hj]
  refine integral_mono (residual_weighted ν hα hw hv t) (hi.add hj) fun s => ?_
  have hh := profileRemainder_le (planeStripEntropy ν) (exp_pos (t+s)) hw hf hg hle hv
  simpa only [residual, mul_add, mul_left_comm (timeKernel α s) d] using
    mul_le_mul_of_nonneg_left hh (timeKernel_nonneg hα s)

theorem measurable_residualMean (α : ℝ) (hw : AngleTest w) (t : ℝ) :
    Measurable (residualMean ν α w t) := by
  have hm : Measurable (fun p : ℝ × ℝ => timeKernel α p.2 * residual ν w p.1 (t+p.2)) :=
    ((measurable_kernel α).comp measurable_snd).mul
      (measurable_profileRemainder (planeStripEntropy ν)
        (continuous_exp.measurable.comp (measurable_const.add measurable_snd))
        measurable_fst hw.measurable)
  exact hm.stronglyMeasurable.integral_prod_right.measurable

theorem integrable_residualMean (hα : 0 < α) (hw : AngleTest w) (t v : ℝ) :
    IntegrableOn (residualMean ν α w t) (Ioc 0 v) := by
  refine Integrable.of_bound (measurable_residualMean ν α hw t).aestronglyMeasurable
    (cutReading ν α (angleMask w) t) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_of_nonneg (residualMean_nonneg ν hα hw hs.1.le t)]
  exact residualMean_le ν hα hw hs.1.le t

end UniqueCFT.Selection.FiniteArm
end

module

public import UniqueCFT.Lattice.FiniteArm.Secant
public import UniqueCFT.Entropy.Inner.Relative
public import UniqueCFT.Entropy.Inner.Measurable
public import UniqueCFT.Selection.FiniteArm.Absorption

/-!
# Positive masked readings on the original plane

The limiting slope is a measurable limit of finite weighted contacts.
All estimates use the actual relative arm law of the lattice box.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real Loop
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open QFTModel.Ising3D
open scoped Topology

/-- An aperture mask independent of horizontal translations. -/
structure Horizontal (m : ℝ → ℂ → ℝ) (e : ℝ) : Prop where
  valid : Mask m e
  invariant : ∀ r, 0 < r → ∀ (u : ℝ) (z : ℂ), m r ((u : ℂ) + z) = m r z

def cutArm (ν : CriticalState) (m : ℝ → ℂ → ℝ) (v t : ℝ) :=
  armLimit (relativeContact (planeEntropy ν) (exp t) (m (exp t))) v

def cutSlope (ν : CriticalState) (m : ℝ → ℂ → ℝ) (t : ℝ) :=
  armSlope (relativeContact (planeEntropy ν) (exp t) (m (exp t)))

def cutReading (ν : CriticalState) (α : ℝ) (m : ℝ → ℂ → ℝ) :=
  smooth α (cutSlope ν m)

variable {m n : ℝ → ℂ → ℝ} {α e f v c : ℝ} (ν : CriticalState)

theorem Horizontal.arm (h : Horizontal m e) (t : ℝ) :
    ArmLaw (relativeContact (planeEntropy ν) (exp t) (m (exp t)))
      (straightLog (planeEntropy ν) t) :=
  relative_armLaw (planeStripEntropy ν) (exp_pos _) h.valid (h.invariant _ (exp_pos _))

theorem Horizontal.limit_measurable (h : Horizontal m e) (hv : 0 ≤ v) :
    Measurable (cutArm ν m v) := by
  let F (j : ℕ) (t : ℝ) := relativeContact (planeEntropy ν) (exp t) (m (exp t)) v j
  have hm (j : ℕ) : Measurable (F j) :=
    (measurable_weightedContact (planeEntropy ν) j v h.valid).comp continuous_exp.measurable
  exact measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr fun t =>
    ((h.arm ν t).tendsto_limit hv).comp tendsto_natCast_atTop_atTop)

theorem Horizontal.slope_measurable (h : Horizontal m e) : Measurable (cutSlope ν m) := by
  let F (j : ℕ) (t : ℝ) := cutArm ν m (dyadic j) t / dyadic j
  have hm (j : ℕ) : Measurable (F j) :=
    (h.limit_measurable ν (dyadic_pos j).le).div_const _
  have hd : Tendsto dyadic atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨dyadic_tendsto,Eventually.of_forall dyadic_pos⟩
  exact measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr fun t =>
    (h.arm ν t).tendsto_slope.comp hd)

theorem Horizontal.slope_bounds (h : Horizontal m e) (t : ℝ) :
    cutSlope ν m t ∈ Icc 0 (straightLog (planeEntropy ν) t) :=
  ⟨(h.arm ν t).slope_nonneg,(h.arm ν t).slope_bound⟩

theorem weighted_of_straight (hα : 0 < α) {Y : ℝ → ℝ} (hm : Measurable Y)
    (hy : ∀ t, Y t ∈ Icc 0 (straightLog (planeEntropy ν) t)) (t : ℝ) :
    Weighted α Y t := by
  have hf : Measurable (fun s => timeKernel α s * Y (t+s)) :=
    (measurable_kernel _).mul (hm.comp (measurable_const.add measurable_id))
  apply ((planeStraightSmooth ν hα).1 t).mono' hf.aestronglyMeasurable
  filter_upwards with s
  change ‖timeKernel α s * Y (t+s)‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (timeKernel_nonneg hα _) (hy _).1)]
  exact mul_le_mul_of_nonneg_left (hy _).2 (timeKernel_nonneg hα _)

theorem Horizontal.slope_weighted (h : Horizontal m e) (hα : 0 < α) (t : ℝ) :
    Weighted α (cutSlope ν m) t :=
  weighted_of_straight ν hα (h.slope_measurable ν) (h.slope_bounds ν) t

theorem Horizontal.reading_nonneg (h : Horizontal m e) (hα : 0 < α) (t : ℝ) :
    0 ≤ cutReading ν α m t :=
  smooth_nonneg hα (fun s => (h.slope_bounds ν s).1) t

/-- A mask comparison survives the two successive limits defining the
slope. The factor is retained to compare a full power mask to a reserve. -/
theorem cutSlope_mono (hm : Horizontal m e) (hn : Horizontal n f)
    (h : ∀ r, 0 < r → ∀ z, c * m r z ≤ n r z) (t : ℝ) :
    c * cutSlope ν m t ≤ cutSlope ν n t := by
  refine le_of_tendsto_of_tendsto ((hm.arm ν t).tendsto_slope.const_mul c)
    (hn.arm ν t).tendsto_slope ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : 0 < a := ha
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ ha'.le
  refine le_of_tendsto_of_tendsto (((hm.arm ν t).tendsto_limit ha'.le).const_mul c)
    ((hn.arm ν t).tendsto_limit ha'.le) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
  have hs := planeStripEntropy ν
  have hu := mul_nonneg hb (exp_pos t).le
  have hv := mul_nonneg ha'.le (exp_pos t).le
  rw [relativeContact, relativeContact, weightedContact, weightedContact, ← integral_const_mul]
  refine integral_mono ((integrable_capReading hs.site (window_wing _ _ _) _ _
    (hm.valid.at_radius _) (hm.valid.abs_le_one _)).const_mul c)
    (integrable_capReading hs.site (window_wing _ _ _) _ _
      (hn.valid.at_radius _) (hn.valid.abs_le_one _)) ?_
  intro ω
  have hd := sites_disjoint (window_wing _ _ _) (window_wing _ _ _)
    (wing_disjoint (exp t) hu hv).symm ω
  simp only [capReading, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _ (exp_pos _) _)
    (siteGain_nonneg hs.submod (Finset.disjoint_left.mp hd hi))

theorem cutReading_mono (hα : 0 < α) (hm : Horizontal m e) (hn : Horizontal n f)
    (h : ∀ r, 0 < r → ∀ z, c * m r z ≤ n r z) (t : ℝ) :
    c * cutReading ν α m t ≤ cutReading ν α n t := by
  rw [cutReading,cutReading,smooth,smooth, ← integral_const_mul]
  refine integral_mono ((hm.slope_weighted ν hα t).const_mul c)
    (hn.slope_weighted ν hα t) ?_
  intro s
  dsimp only
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (cutSlope_mono ν hm hn h _) (timeKernel_nonneg hα _)

end UniqueCFT.Selection.FiniteArm
end

module

public import UniqueCFT.Selection.FiniteArm.Interval
public import UniqueCFT.Selection.FiniteArm.Average

/-!
# Growth of finite-length contacts

Only lengths below the radius enter the growth hypothesis. Concavity
extends it to a fixed finite range and supplies the integrability of
every positive secant. No control of the initial slope is needed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Set Filter MeasureTheory Real
open UniqueCFT.Entropy.FiniteArm

/-- The physical arm at dimensionless length v and log radius s. -/
def relativeArm (F : ℝ → ℝ → ℝ) (v s : ℝ) := F (exp s) (v * exp s)

/-- The positive-length integral estimate in the local budget argument. -/
structure Growth (α γ B : ℝ) (F : ℝ → ℝ → ℝ) : Prop where
  positive : 0 < α
  measurable : Measurable (Function.uncurry (relativeArm F))
  nonneg : ∀ s : ℝ, ∀ t : ℝ, 0 < t → 0 ≤ F (exp s) t
  slope : ∀ᵐ s : ℝ, AntitoneOn (fun t => F (exp s) t / t) (Ioi 0)
  small : ∀ v ∈ Ioo (0 : ℝ) 1, MeanBound α (relativeArm F v) (B * v ^ (1-γ))

variable {α γ B C u v : ℝ} {F : ℝ → ℝ → ℝ}

theorem Growth.relative_measurable (h : Growth α γ B F) (v : ℝ) :
    Measurable (relativeArm F v) :=
  h.measurable.comp (measurable_const.prodMk measurable_id)

theorem Growth.relative_nonneg (h : Growth α γ B F) (hv : 0 < v) (s : ℝ) :
    0 ≤ relativeArm F v s := h.nonneg _ _ (mul_pos hv (exp_pos _))

theorem Growth.bound_nonneg (h : Growth α γ B F) : 0 ≤ B := by
  have hp := h.relative_nonneg (by norm_num : (0:ℝ) < 1/2)
  have hi := ((h.small _ ⟨by norm_num, by norm_num⟩).budget h.positive
    (h.relative_measurable _) hp).bound_nonneg
  exact nonneg_of_mul_nonneg_left hi (by positivity)

/-- Compare with the shorter relative length v/C. -/
theorem Growth.scale (h : Growth α γ B F) (hv : 0 < v) (hc : 1 ≤ C) (hc' : v < C) :
    Budget α (C * (B * (v / C) ^ (1-γ))) (relativeArm F v) := by
  have hC := zero_lt_one.trans_le hc
  have hu := div_pos hv hC
  have hb := (h.small _ ⟨hu,(div_lt_one hC).mpr hc'⟩).scale hC.le
  have hp (s : ℝ) := mul_nonneg (timeKernel_nonneg h.positive s) (h.relative_nonneg hv s)
  have he : ∀ᵐ s : ℝ, timeKernel α s * relativeArm F v s ≤
      timeKernel α s * (C * relativeArm F (v/C) s) := by
    filter_upwards [h.slope] with s hs
    have hd := scaled_antitone (exp_pos s) hs hu hv (div_le_self hv.le hc)
    rw [secant,secant,div_div_eq_mul_div,div_le_div_iff_of_pos_right hv] at hd
    exact mul_le_mul_of_nonneg_left ((mul_comm _ _).ge.trans' hd) (timeKernel_nonneg h.positive s)
  have hi : Integrable (fun s => timeKernel α s * relativeArm F v s) := by
    apply hb.integrable.mono'
      ((Loop.measurable_kernel _).mul (h.relative_measurable v)).aestronglyMeasurable
    filter_upwards [he] with s hs
    exact (Real.norm_of_nonneg (hp s)).le.trans hs
  exact MeanBound.budget ⟨hi,(integral_mono_ae hi hb.integrable he).trans hb.upper⟩ h.positive
    (h.relative_measurable _) (h.relative_nonneg hv)

theorem Growth.arms (h : Growth α γ B F) : Arms α F := by
  refine ⟨Eventually.of_forall h.nonneg,h.slope,?_⟩
  intro v hv
  have hi := (h.scale hv (by linarith : 1 ≤ v+1) (by linarith)).mean.integrable
  simpa only [secant,relativeArm,mul_div_assoc] using hi.div_const v

end UniqueCFT.Selection.FiniteArm
end

module

public import UniqueCFT.Lattice.Loop.ForceAnnulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compact-interval integrability of the angular comparison in
physical and logarithmic radius, directly from the site bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open MeasureTheory Set Filter Metric Real QFTModel.Ising3D
open UniqueCFT.Selection UniqueCFT.Selection.Loop UniqueCFT.Selection.WingMotion

variable (ν : CriticalState) {β b θ m t : ℝ}


theorem shell_log_measurable (β b : ℝ) :
    Measurable (shellLog (planeEntropy ν) (armLength 8) β b) :=
  (shellLog_measurable (planeStripEntropy ν) (armLength_measurable 8) β).comp
    (measurable_const.prodMk measurable_id')

theorem shell_size (hβ : 0 < β) (hb : 0 < b) {c : ℝ} (ht : t ≤ c) :
    ‖shellLog (planeEntropy ν) (armLength 8) β b t‖ ≤
      (β/4 * ((exp c)^2 * (log 2 + log 2))) * volume.real (Sector.core (β/4) b) := by
  have hs := planeStripEntropy ν
  have hh : 0 ≤ β/4 := by positivity
  refine norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top ?_
  intro φ hφ
  have hp := Sector.core_subset hb hφ
  have hm := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  rw [Real.norm_of_nonneg (shell_nonneg _ _ _ _ _ hp.1.le),shell,← mul_sub,
    Shoulder.isolated,capDrop,sub_sub_sub_cancel_left]
  refine mul_le_mul hp.2 (max_le (by positivity) ?_) (le_max_left _ _) hh
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((abs_sub _ _).trans
    (add_le_add (frontDensity_abs_le hs.site _ _) (TwoSided.pressure_bound hs.site _ _))))
    (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (exp_pos t).le (exp_le_exp.mpr ht) 2) (add_nonneg hm hm))

theorem shell_integrable_time (hβ : β ∈ Ioc (0:ℝ) (1/1000000))
    (hb : b ∈ Ioc 0 (β/4)) (a c : ℝ) :
    IntegrableOn (shellLog (planeEntropy ν) (armLength 8) β b) (Icc a c) :=
  Integrable.of_bound (shell_log_measurable ν β b).aestronglyMeasurable _
    ((ae_restrict_mem measurableSet_Icc).mono fun _ ht => shell_size ν hβ.1 hb.1 ht.2)

theorem shell_integrable_radius (hβ : β ∈ Ioc (0:ℝ) (1/1000000))
    (hb : b ∈ Ioc 0 (β/4)) {N : ℝ} (hN : 0 < N) :
    IntegrableOn (fun r => shellLog (planeEntropy ν) (armLength 8) β b (log r) / r)
      (Icc N (2*N)) := by
  have hm := ((shell_log_measurable ν β b).comp measurable_log).div measurable_id'
  refine Integrable.of_bound hm.aestronglyMeasurable
    ((β/4 * ((exp (log (2*N)))^2 * (log 2 + log 2))) *
      volume.real (Sector.core (β/4) b) / N) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  have hr' := hN.trans_le hr.1
  simp only [norm_div,Real.norm_of_nonneg hr'.le]
  exact (div_le_div_of_nonneg_left (norm_nonneg _) hN hr.1).trans
    (div_le_div_of_nonneg_right (shell_size ν hβ.1 hb.1 (log_le_log hr' hr.2)) hN.le)

end UniqueCFT.Entropy.Sweep.Inner.Far
end

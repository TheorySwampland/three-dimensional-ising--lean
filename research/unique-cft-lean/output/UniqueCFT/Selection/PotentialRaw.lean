module

public import UniqueCFT.Selection.PotentialGrowth
public import UniqueCFT.Selection.PotentialAngular
import Mathlib.Tactic.Linarith

/-! From a measurable, monotone raw angular reading of polynomial
log-time growth to all the fixed-aperture table estimates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set
open scoped Interval Topology

/-- Uniform bounds for the unsmoothed physical reading. The interval
of angles is open at zero, allowing a discontinuity there. -/
structure AngularBounds (U : ℝ × ℝ → ℝ → ℝ) (a b η C : ℝ) (d : ℕ) : Prop where
  width : a < b
  scale : 0 < η
  nonneg : 0 ≤ C
  measurable : Measurable (Function.uncurry U)
  mono : ∀ᵐ z ∂radiusLaw a b, MonotoneOn (U (logRadii z)) (Ioc 0 η)
  bound : ∀ᵐ z ∂radiusLaw a b, ∀ v ∈ Ioc 0 η,
    |U (logRadii z) v| ≤ C * (1 + |z.2|) ^ d

/-- Average of the physical profile at one continuous aperture. -/
def angularAt (ρ : ℝ → ℝ) (U : ℝ × ℝ → ℝ → ℝ) (ε : ℝ) (z : ℝ × ℝ) : ℝ :=
  angleAverage ρ (U z) ε

variable {U : ℝ × ℝ → ℝ → ℝ} {ρ : ℝ → ℝ} {α a b η ε θ C p : ℝ} {d : ℕ}

/-- Scaling by a normalized angle stays in the domain of the raw reading. -/
private theorem scaled_mem {v : ℝ} (hε : ε ∈ Ioc 0 η) (hv : v ∈ Ioc (0 : ℝ) 1) :
    ε * v ∈ Ioc 0 η :=
  ⟨mul_pos hε.1 hv.1, (mul_le_of_le_one_right hε.1.le hv.2).trans hε.2⟩

/-- Integrability of the angular test, including its lower endpoint. -/
theorem AngularBounds.integrable (h : AngularBounds U a b η C d)
    (hρ : AngleDensity ρ p) (hm : Measurable ρ) (hε : ε ∈ Ioc 0 η) :
    ∀ᵐ z ∂radiusLaw a b,
      IntervalIntegrable (fun u => ρ u * U (logRadii z) (ε * u)) volume 0 1 := by
  filter_upwards [h.bound] with z hz
  have hU : Measurable (fun u => U (logRadii z) (ε * u)) :=
    h.measurable.comp (measurable_const.prodMk (measurable_const.mul measurable_id'))
  refine (hρ.integrable.mul_const (C * (1 + |z.2|) ^ d)).mono_fun
    (hm.mul hU).aestronglyMeasurable ?_
  rw [uIoc_of_le zero_le_one]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul (ρ u)]
  exact mul_le_mul_of_nonneg_left ((hz _ (scaled_mem hε hu)).trans (le_abs_self _))
    (abs_nonneg _)

/-- The angular expectation has the same polynomial majorant as the
unsmoothed reading. -/
theorem AngularBounds.growth (h : AngularBounds U a b η C d)
    (hρ : AngleDensity ρ p) (hm : Measurable ρ) (hε : ε ∈ Ioc 0 η) :
    RadiusGrowth (angularAt ρ U ε) a b C d := by
  refine ⟨h.width, h.nonneg, angularTable.measurable hm h.measurable (fun _ => ε) 0, ?_⟩
  filter_upwards [h.integrable hρ hm hε, h.bound] with z hi hz
  have he := (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hi.abs
      (hρ.integrable.mul_const (C * (1 + |z.2|) ^ d)) (by
        intro u hu
        rw [abs_mul, abs_of_nonneg (hρ.nonneg u hu)]
        exact mul_le_mul_of_nonneg_left (hz _ (scaled_mem hε (Ioo_subset_Ioc_self hu)))
          (hρ.nonneg u hu)))
  rw [intervalIntegral.integral_mul_const, hρ.mass, one_mul] at he
  exact he

/-- Order of the two angular readings, before time smoothing. -/
theorem AngularBounds.angular_order (h : AngularBounds U a b η C d)
    (hρ : AngleDensity ρ p) (hm : Measurable ρ)
    (hε : 0 < ε) (hθ : θ ≤ η) (hle : ε ≤ θ) :
    ∀ᵐ z ∂radiusLaw a b, angularAt ρ U ε (logRadii z) ≤ angularAt ρ U θ (logRadii z) := by
  have he : ε ∈ Ioc 0 η := ⟨hε, hle.trans hθ⟩
  have ht : θ ∈ Ioc 0 η := ⟨hε.trans_le hle, hθ⟩
  filter_upwards [h.integrable hρ hm he, h.integrable hρ hm ht, h.mono] with z hi hj hz
  apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hi hj
  intro u hu
  exact mul_le_mul_of_nonneg_left
    (hz (scaled_mem he (Ioo_subset_Ioc_self hu)) (scaled_mem ht (Ioo_subset_Ioc_self hu))
      (mul_le_mul_of_nonneg_right hle hu.1.le)) (hρ.nonneg _ hu)

/-- The entire time-smoothed table is nondecreasing in aperture. -/
theorem AngularBounds.table_order (h : AngularBounds U a b η C d)
    (hρ : AngleDensity ρ p) (hm : Measurable ρ) (hα : 0 < α)
    (hε : 0 < ε) (hθ : θ ≤ η) (hle : ε ≤ θ) (t : ℝ) :
    radiusTable α a b (angularAt ρ U ε) t ≤ radiusTable α a b (angularAt ρ U θ) t := by
  have hi := ((h.growth hρ hm ⟨hε, hle.trans hθ⟩).data hα).center hα t
  have hj := ((h.growth hρ hm ⟨hε.trans_le hle, hθ⟩).data hα).center hα t
  exact integral_mono_ae hi.integrable hj.integrable
    ((h.angular_order hρ hm hε hθ hle).mono fun _ hz =>
      mul_le_mul_of_nonneg_left hz (timeKernel_nonneg hα _))

end UniqueCFT.Selection
end

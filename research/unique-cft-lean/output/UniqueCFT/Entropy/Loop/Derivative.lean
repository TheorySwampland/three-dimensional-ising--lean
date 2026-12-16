module

public import UniqueCFT.Entropy.Loop.Slice
public import UniqueCFT.Entropy.Loop.PolarRadius
public import UniqueCFT.Entropy.Loop.Regular
public import UniqueCFT.Geometry.ArcCapPressure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! First variation of the rotating arc entropy. The exact lattice
increment and one-dimensional differentiation yield the velocity
formula almost everywhere, with no smoothness of the pressure assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Real MeasureTheory Filter Set Geometry
open scoped Interval Topology

variable {d r M : ℝ} {S : Finset Site → ℝ}

theorem Gap.deriv_slice (h : Gap d r) (hs : Submodular S) (ht : TranslationInvariant S)
    (hm : SiteBound S M) :
    ∀ᵐ θ ∂volume.restrict (uIoc (3 * angleWidth) (4 * angleWidth)),
      deriv (entropy S d r) θ = slice S d r θ := by
  have ha : 3 * angleWidth ≤ 4 * angleWidth := by linarith [angleWidth_pos]
  have hb : 4 * angleWidth = π / 2 := by unfold angleWidth; ring
  rw [uIoc_of_le ha, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [(h.slice_integrable hm (3 * angleWidth) (4 * angleWidth)).ae_hasDerivAt_integral]
    with θ hθ he
  rw [uIcc_of_le ha] at hθ
  have hf := (hθ (Ioo_subset_Icc_self he) _ (left_mem_Icc.mpr ha)).const_add
    (entropy S d r (3 * angleWidth))
  apply HasDerivAt.deriv
  apply hf.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds he.1 he.2] with x hx
  have hp := angleWidth_pos
  rw [← h.slice_increment hs ht hm ⟨by linarith, by linarith⟩
    ⟨by linarith [hx.1], by linarith [hx.2]⟩ hx.1.le, add_sub_cancel]

/-- Angular pressure at the cap point measured from the inner contact.
The radial parametrization has the opposite orientation: its angles
zero and π correspond to the outer and inner radii respectively. -/
def angular (S : Finset Site → ℝ) (d r θ φ : ℝ) : ℝ :=
  pressure S d r (tracePoint d r θ (capRadius d r (π-φ)))

theorem measurable_angular (S : Finset Site → ℝ) (d r : ℝ) :
    Measurable (Function.uncurry (angular S d r)) := by
  have hc : Continuous (capRadius d r) := by unfold capRadius; fun_prop
  exact (measurable_pressure S d r).comp ((measurable_tracePoint d r).comp
    (measurable_fst.prodMk (hc.measurable.comp (measurable_const.sub measurable_snd))))

theorem angular_bound (hm : SiteBound S M) (d r θ φ : ℝ) : |angular S d r θ φ| ≤ M :=
  pressure_bound hm _ _ _

def capPressure (hm : SiteBound S M) (d r θ : ℝ) : CapPressure where
  H := angular S d r θ
  weighted := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le]
    have hm' : Measurable (fun φ : ℝ => (θ, φ)) := measurable_const.prodMk measurable_id
    have ha : Measurable (angular S d r θ) := by
      simpa only [Function.comp_def, Function.uncurry] using (measurable_angular S d r).comp hm'
    apply Integrable.of_bound (measurable_sin.mul ha).aestronglyMeasurable M
    filter_upwards with φ
    change ‖sin φ * angular S d r θ φ‖ ≤ M
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans (angular_bound hm _ _ _ _)

theorem Gap.slice_angular (h : Gap d r) (S : Finset Site → ℝ) (θ : ℝ) :
    slice S d r θ = d * r * ∫ φ in (0 : ℝ)..π, sin φ * angular S d r θ φ := by
  have he := h.radial_integral (fun ρ => pressure S d r (tracePoint d r θ ρ))
  have hf := intervalIntegral.integral_comp_sub_left (a := 0) (b := π)
    (fun φ => sin φ * pressure S d r (tracePoint d r θ (capRadius d r φ))) π
  simp only [sin_pi_sub, sub_self, sub_zero] at hf
  exact he.trans (congrArg ((d*r) * ·) hf.symm)

/-- The angular length variable is unscaled. Both physical length
factors in the velocity formula are converted to lattice units. -/
theorem derivative {N R y : ℝ} (h : Gap (N * R + N * y) (N * y))
    (hs : Submodular S) (ht : TranslationInvariant S) (hm : SiteBound S M) :
    ∀ᵐ θ ∂volume.restrict (uIoc (3 * angleWidth) (4 * angleWidth)),
      deriv (actual S h).F θ = (capPressure hm (N * R + N * y) (N * y) θ).speed N R y := by
  filter_upwards [h.deriv_slice hs ht hm] with θ hθ
  change deriv (entropy S (N * R + N * y) (N * y)) θ = _
  rw [hθ, h.slice_angular, CapPressure.speed]
  simp only [capPressure]
  ring

end UniqueCFT.Entropy.Sweep.ArcLoop
end

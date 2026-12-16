module

public import UniqueCFT.Model.StripCanonical
public import UniqueCFT.Lattice.Strip.Lower.Canonical
public import UniqueCFT.Lattice.Loop.Time
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Passage of the logarithmically averaged strip term

The common bound comes from the critical lattice itself. Only the
fixed positive-distance rectangle comparisons are required to identify
this term on the continuum field.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy.Sweep Selection Selection.Loop Filter Set Real MeasureTheory
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {i : FieldLaw → ℝ → ℝ} {t : ℕ → ℝ} {α : ℝ}

theorem ReadsRectangles.canonicalRate {J : FieldLaw → ℝ → ℝ → ℝ → ℝ}
    (h : ReadsRectangles ν p J) :
    HasStripReading ν p (fun η => Entropy.Sweep.canonicalRate (J η)) := by
  intro a μ ht w hw
  exact planeStrip_canonical ν (inverse_mesh_atTop ht.1) tendsto_const_nhds hw (h ht)

theorem continuous_planePairLog (ν : CriticalState) :
    Continuous (pairLog (planeEntropy ν)) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have hu : ContinuousAt (fun x : ℝ => 2*exp x) u :=
    (continuous_exp.const_mul 2).continuousAt
  have hv := ((planeStripEntropy ν).stripGap_continuousAt (mul_pos two_pos (exp_pos u))).comp
    (f := fun x : ℝ => 2*exp x) hu
  exact (continuous_exp.continuousAt (x := u)).mul hv

/-- The limiting value in each translated time window. -/
theorem HasStripReading.shift (h : HasStripReading ν p i)
    (ht : Tendsto t atTop atTop)
    (hm : Tendsto (magneticOrbit ν p ∘ t) atTop (𝓝 (lawProfile μ))) (v : ℝ) :
    Tendsto (fun n => pairLog (planeEntropy ν) (t n + v)) atTop
      (𝓝 (exp v * i μ (2 * exp v))) := by
  have hl := (isSubsequentialScalingLimit_iff_magneticOrbit ht).mpr hm
  apply ((h hl (mul_pos two_pos (exp_pos v))).const_mul (exp v)).congr
  intro n
  rw [pairLog, exp_add, exp_neg, inv_inv, show exp (t n) * (2*exp v) =
    2*(exp (t n)*exp v) by ring]
  ring

/-- Strip information per logarithmic unit after smoothing with the
two-sided exponential density. -/
def stripAverage (i : FieldLaw → ℝ → ℝ) (α : ℝ) (μ : FieldLaw) : ℝ :=
  ∫ v, timeKernel α v * (exp v * i μ (2*exp v))

theorem HasStripReading.average (h : HasStripReading ν p i) (hα : 0 < α)
    (ht : Tendsto t atTop atTop)
    (hm : Tendsto (magneticOrbit ν p ∘ t) atTop (𝓝 (lawProfile μ))) :
    Tendsto (smooth α (pairLog (planeEntropy ν)) ∘ t) atTop (𝓝 (stripAverage i α μ)) := by
  obtain ⟨K, _, hk⟩ := planePairLog_bounds ν
  apply tendsto_integral_of_dominated_convergence
    (F := fun n v => timeKernel α v * pairLog (planeEntropy ν) (t n + v))
    (f := fun v => timeKernel α v * (exp v * i μ (2*exp v)))
    (fun v => ‖timeKernel α v‖ * K)
  · intro n
    exact ((measurable_kernel α).mul ((continuous_planePairLog ν).measurable.comp
      (measurable_const.add measurable_id))).aestronglyMeasurable
  · exact (kernel_integrable hα).norm.mul_const K
  · intro n
    filter_upwards with v
    rw [norm_mul, Real.norm_of_nonneg (hk (t n + v)).1]
    exact mul_le_mul_of_nonneg_left (hk _).2 (norm_nonneg _)
  · exact Eventually.of_forall fun v => (h.shift ht hm v).const_mul _

/-- At a scale fixed point the common time average has no dependence
on the choice of smoothing length. -/
theorem HasStripReading.average_fixed (h : HasStripReading ν p i) (hα : 0 < α)
    {a : ℕ → ℝ} {Δ : ℝ} (ht : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) : stripAverage i α μ = i μ 1 / 2 := by
  have he (v : ℝ) : exp v * i μ (2 * exp v) = i μ 1 / 2 := by
    rw [h.fixed ht hs (mul_pos two_pos (exp_pos v))]
    field_simp
  unfold stripAverage
  simp_rw [he]
  rw [integral_mul_const, kernel_mass hα, one_mul]

end UniqueCFT
end

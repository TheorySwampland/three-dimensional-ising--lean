module

public import UniqueCFT.Entropy.Repair.Torque
public import UniqueCFT.Geometry.ArcChain

/-! The four physical arcs, at any common scale, inherit zero torque
from the entropy comparison of the patched disk and its rotation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Geometry.CapGraph Geometry.FourArc Sweep Filter Set MeasureTheory

variable {S : Finset Site → ℝ} {M N R r a : ℝ} {g : CapGraph}

theorem integrable_torque (hm : SiteBound S M) (g : CapGraph) (u v : ℝ) :
    IntervalIntegrable (fun x => g.speed x * pressure S g.body (g.edge x)) volume u v := by
  have hi : Continuous (fun x : ℝ => (|x| + |g.height x|) * M) :=
    (continuous_abs.add g.lip.continuous.abs).mul continuous_const
  have hp := (measurable_pressure S (window_body g)).comp g.continuous_edge.measurable
  apply (hi.intervalIntegrable u v).mono_fun'
    (g.measurable_speed.mul hp).aestronglyMeasurable
  filter_upwards with x
  have hd : |deriv g.height x| ≤ 1 := by
    simpa only [Real.norm_eq_abs, NNReal.coe_one] using norm_deriv_le_of_lipschitz (x₀ := x) g.lip
  have hs : |g.speed x| ≤ |x| + |g.height x| := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) hd) _
  rw [Pi.mul_apply, Function.comp_apply, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul hs (pressure_bound hm _ _) (abs_nonneg _)
    (add_nonneg (abs_nonneg _) (abs_nonneg _))

theorem chain_torque (hs : Submodular S) (ht : TranslationInvariant S) (hm : SiteBound S M)
    (h : Patch g R r a) :
    chainLoad (fun z => pressure S g.body (asComplex z)) R r a = 0 :=
  (h.integral _ (integrable_torque hm g)).trans (torque hs ht hm h.supported)

/-- The pressure includes the area conversion factor N², so that
the geometric lever and the signed length are in physical units. -/
def scaledPressure (S : Finset Site → ℝ) (g : CapGraph) (N : ℝ) (z : Plane) : ℝ :=
  N ^ 2 * pressure S g.body (asComplex (N • z))

theorem scaled_torque (hs : Submodular S) (ht : TranslationInvariant S) (hm : SiteBound S M)
    (h : Patch g (N * R) (N * r) a) : chainLoad (scaledPressure S g N) R r a = 0 := by
  have he := chain_torque hs ht hm h
  rw [scale_chain] at he
  exact he

end UniqueCFT.Entropy.Repair
end

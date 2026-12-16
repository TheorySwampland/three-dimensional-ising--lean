module

public import UniqueCFT.Conformal.Diamond.Generator
public import UniqueCFT.Geometry.Cone.Diamond
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Assembly of the two-ended cap calculation, the shared height window
and the wedge limits. The finite height reading already determines the
future-cone intercept by exhaustion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open MeasureTheory Set Filter QFTInfra.Foundation
open scoped Topology

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]

/-- A common direction patch of boosted cap identities. The auxiliary
quadratic deficit and its leading coefficient may depend on each line
and each scalar probe. -/
def AxisCaps (U : Set (Point 2)) (L : ℝ) (K : Point 2 → Point 2 → E)
    (F : ι → E →ₗ[ℝ] ℝ) : Prop :=
  ∀ i x n, n ∈ U → minkowski n n = 1 → ∃ (p : ℝ) (q : ℝ → ℝ),
    Geometry.Cone.AxisHeights L p q (fun T l => F i (K (x + T • n) (l • n)))

variable {U : Set (Point 2)} {L : ℝ} {K : Point 2 → Point 2 → E}
    {D : E} {P : Point 2 →ₗ[ℝ] E} {F : ι → E →ₗ[ℝ] ℝ}
    {B : Fin 2 → E}

theorem AxisCaps.quadratic (h : AxisCaps U L K F) : AxisQuadratic U L K F := by
  intro i x n hn hn'
  obtain ⟨p, q, hq⟩ := h i x n hn hn'
  obtain ⟨b, c, he, hv⟩ := hq.diamond
  exact ⟨p, b, c, fun T l hl => by rw [hv T l hl, he T]⟩

private theorem tendsto_ray_tail (μ : Measure (Point 2)) [IsFiniteMeasure μ] (n : Point 2) :
    Tendsto (fun l => μ.real {ω | l ≤ heightRay ω n}) atTop (𝓝 0) := by
  let I := fun l : ℝ => {ω | l ≤ heightRay ω n}.indicator (fun _ => (1 : ℝ))
  have hm (l : ℝ) : MeasurableSet {ω | l ≤ heightRay ω n} :=
    measurableSet_le measurable_const (measurable_heightRay n)
  have hi : Tendsto (fun l => ∫ ω, I l ω ∂μ) atTop (𝓝 (∫ _ω, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      (Eventually.of_forall fun l => (measurable_const.indicator (hm l)).aestronglyMeasurable)
      ?_ (integrable_const _) ?_
    · refine Eventually.of_forall fun l => Eventually.of_forall fun ω => ?_
      simp only [I, indicator]
      split <;> simp
    · refine Eventually.of_forall fun ω => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (heightRay ω n)] with l hl
      exact (indicator_of_notMem (show ω ∉ {ω | l ≤ heightRay ω n} from hl.not_ge) _).symm
  simpa only [I, integral_indicator_const _ (hm _), smul_eq_mul, mul_one, integral_zero] using hi

/-- The common finite window determines the intercept without a
separate assumption of operator convergence at the future cone. -/
theorem coneLimit_of_height (h : ∀ x i, HeightReading U K D P x (F i)) :
    ConeLimit U K D P F := by
  intro i x n hn hn'
  obtain ⟨μ, b, _, hω, ht⟩ := h x i
  have hu := (tendsto_ray_tail μ n).const_sub (F i (D - P x))
  rw [sub_zero] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop b] with l hl hl'
  rw [heightRay_tail hω n hl, ht n hn hn' l hl hl', map_sub (F i) (D - P x), sub_sub_cancel]

/-- The full polynomial of a translated diamond now needs only cap
heights, a common height reading and two weak wedge limits. -/
theorem AxisCaps.data (h : AxisCaps U L K F) (hu : U ∈ 𝓝 time) (hs : Separates F)
    (hr : ∀ x i, HeightReading U K D P x (F i)) (hw : WeakWedgeLimit K B F) :
    AxisData U L K D P B F :=
  ⟨hu, hs, h.quadratic, coneLimit_of_height hr, hw, hr⟩

end UniqueCFT.Diamond
end

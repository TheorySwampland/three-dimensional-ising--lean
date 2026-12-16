module

public import UniqueCFT.Selection.PotentialRadius
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith

/-! Differentiability in time follows from the exponential kernel, even
for rough raw profiles. The kernel corner lies on a null time fiber,
and a local Lipschitz estimate suffices for differentiating the integral. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set
open scoped Topology

/-- Derivative in the center t of the time kernel at a fixed reading
time u. The convention at the corner has no effect on its integrals. -/
def centerRate (α t u : ℝ) : ℝ :=
  if t < u then α * timeKernel α (u - t) else -α * timeKernel α (u - t)

variable {α t u : ℝ}

theorem centerRate.measurable (α t : ℝ) : Measurable (centerRate α t) := by
  have hm : Measurable (fun u => timeKernel α (u - t)) :=
    (continuous_timeKernel α).measurable.comp (measurable_id'.sub measurable_const)
  exact Measurable.ite measurableSet_Ioi (measurable_const.mul hm) (measurable_const.mul hm)

theorem centerRate.hasDerivAt (α : ℝ) (hu : u ≠ t) :
    HasDerivAt (fun x => timeKernel α (u - x)) (centerRate α t u) t := by
  rcases lt_or_gt_of_ne hu with hut | htu
  · have he : HasDerivAt (fun x => |u - x|) 1 t := by
      apply ((hasDerivAt_id' t).sub_const u).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hut] with x hx
      rw [abs_of_neg (sub_neg.mpr hx), neg_sub]
    rw [centerRate, ite_eq_right hut.not_gt]
    have hd := ((he.const_mul (-α)).exp).const_mul (α / 2)
    unfold timeKernel
    convert hd using 1
    ring
  · have he : HasDerivAt (fun x => |u - x|) (-1) t := by
      apply ((hasDerivAt_id' t).const_sub u).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds htu] with x hx
      rw [abs_of_pos (sub_pos.mpr hx)]
    rw [centerRate, ite_eq_left htu]
    have hd := ((he.const_mul (-α)).exp).const_mul (α / 2)
    unfold timeKernel
    convert hd using 1
    ring

/-- All kernel differences within a unit ball about t are controlled by
the kernel at t. -/
theorem timeKernel_lipschitz (hα : 0 < α) (t u y : ℝ) :
    LipschitzOnWith (Real.nnabs (α * Real.exp α * |timeKernel α (u - t) * y|))
      (fun x => timeKernel α (u - x) * y) (Metric.ball t 1) := by
  have hbound (x : ℝ) (hx : x ∈ Metric.ball t 1) (v : ℝ) :
      timeKernel α (u - x) - timeKernel α (u - v) ≤
        α * Real.exp α * timeKernel α (u - t) * |x - v| := by
    have hnear : |t - x| ≤ 1 := by
      rw [abs_sub_comm, ← Real.dist_eq]
      exact (Metric.mem_ball.mp hx).le
    have he := timeKernel_add hα hnear (u - t)
    rw [show u - t + (t - x) = u - x by ring] at he
    have hd := timeKernel_loss hα (u - x) (u - v)
    rw [show u - x - (u - v) = v - x by ring, abs_sub_comm v x] at hd
    linarith only [hd, mul_le_mul_of_nonneg_left he (mul_nonneg hα.le (abs_nonneg (x - v)))]
  apply lipschitzOnWith_iff_norm_sub_le.mpr
  intro x hx v hv
  have he := hbound v hv x
  rw [abs_sub_comm v x] at he
  have hpair := abs_sub_le_iff.mpr ⟨hbound x hx v, he⟩
  have hnon : 0 ≤ α * Real.exp α * |timeKernel α (u - t) * y| :=
    mul_nonneg (mul_pos hα (Real.exp_pos _)).le (abs_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← sub_mul, abs_mul, Real.coe_nnabs,
    abs_of_nonneg hnon, abs_mul (timeKernel α _), abs_of_nonneg (timeKernel_nonneg hα _)]
  exact (mul_le_mul_of_nonneg_right hpair (abs_nonneg _)).trans_eq (by ring)

variable {a b : ℝ} {F : ℝ × ℝ → ℝ}

/-- The time derivative of every fixed table is a signed kernel average.
Its existence uses only the reference exponential integrability. -/
theorem RadiusData.hasDerivAt (h : RadiusData α a b F) (hα : 0 < α) (t : ℝ) :
    HasDerivAt (radiusTable α a b F)
      (∫ z, centerRate α t z.2 * F (logRadii z) ∂radiusLaw a b) t := by
  have hi : Integrable (fun z => timeKernel α (z.2 - t) * F (logRadii z)) (radiusLaw a b) :=
    (h.center hα t).integrable
  have hm (x : ℝ) : Measurable (fun z : (ℝ × ℝ) × ℝ =>
      timeKernel α (z.2 - x) * F (logRadii z)) :=
    ((continuous_timeKernel α).measurable.comp (measurable_snd.sub measurable_const)).mul
      (h.measurable.comp measurable_logRadii)
  have hm' : Measurable (fun z : (ℝ × ℝ) × ℝ => centerRate α t z.2 * F (logRadii z)) :=
    ((centerRate.measurable α t).comp measurable_snd).mul (h.measurable.comp measurable_logRadii)
  have hn : ∀ᵐ u : ℝ, u ≠ t := by
    rw [ae_iff]
    simp only [not_not]
    exact measure_singleton t
  have hne : ∀ᵐ z ∂radiusLaw a b, z.2 ≠ t := Measure.quasiMeasurePreserving_snd.ae hn
  exact (hasDerivAt_integral_of_dominated_loc_of_lip
    (F := fun x z => timeKernel α (z.2 - x) * F (logRadii z))
    (Metric.ball_mem_nhds t zero_lt_one) (Eventually.of_forall fun x => (hm x).aestronglyMeasurable)
    hi hm'.aestronglyMeasurable
    (Eventually.of_forall fun z => timeKernel_lipschitz hα t z.2 (F (logRadii z)))
    (hi.abs.const_mul (α * Real.exp α))
    (hne.mono fun z hz => (centerRate.hasDerivAt α hz).mul_const (F (logRadii z)))).2

theorem RadiusData.differentiable (h : RadiusData α a b F) (hα : 0 < α) :
    Differentiable ℝ (radiusTable α a b F) :=
  fun t => (h.hasDerivAt hα t).differentiableAt

end UniqueCFT.Selection
end

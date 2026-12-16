module

public import UniqueCFT.Geometry.Cone.Window
public import UniqueCFT.Geometry.Cone.Arcsine
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Exhaustion by positive cutoffs. The vertical limit from shorter
lengths uses precisely the open lower boundary of the height window. The
only angular convergence required from the field is convergence of the
tilted readings to the cap itself. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Cone

open MeasureTheory Filter Set
open scoped Topology

variable {ν : Measure (ℝ × ℝ)} {t : ℝ} {H : ℝ → ℝ → ℝ} {L C : ℝ → ℝ}

/-- Vertical exhaustion follows from the common positive heights. The
right endpoint of the interval of lengths is included. -/
theorem AllHeights.vertical_continuous (h : AllHeights ν t H L)
    (ht : 0 < t) {a : ℝ} (ha : t ≤ a) : ContinuousWithinAt L (Icc t a) a := by
  let W (r : ℝ) := window t (vertical r)
  let I (r : ℝ) := (W r).indicator (fun _ => (1 : ℝ))
  have hm (r) : MeasurableSet (W r) := by
    unfold W window vertical
    exact (measurableSet_lt (by fun_prop) measurable_snd).inter
      (measurableSet_le measurable_snd (by fun_prop))
  have hb (r : ℝ) (hr : r ∈ Icc t a) : W r ⊆ W a :=
    window_anti t (vertical_anti (ht.trans_le hr.1) hr.2)
  have hi (r : ℝ) (hr : t ≤ r) : Integrable (I r) ν :=
    (integrable_indicator_iff (hm r)).mpr (integrableOn_const (h.vertical_gain ht hr).1)
  have hI (r : ℝ) : (∫ w, I r w ∂ν) = ν.real (W r) := by
    rw [show I r = (W r).indicator (fun _ => (1 : ℝ)) by rfl,
      integral_indicator (hm r), setIntegral_const, smul_eq_mul, mul_one]
  have htend : Tendsto (fun r => ∫ w, I r w ∂ν) (𝓝[Icc t a] a) (𝓝 (∫ w, I a w ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun w => ‖I a w‖) _ _ (hi a ha).norm
    · filter_upwards with w
      apply tendsto_const_nhds.congr'
      by_cases hw : w ∈ W a
      · have hval : Tendsto (fun r => vertical r w.1) (𝓝[Icc t a] a)
            (𝓝 (vertical a w.1)) :=
          (show ContinuousAt (fun r => vertical r w.1) a from
            continuousAt_const.div continuousAt_id (ht.trans_le ha).ne').continuousWithinAt
        filter_upwards [hval.eventually (gt_mem_nhds hw.1)] with r hr
        exact (indicator_of_mem hw _).trans
          (indicator_of_mem (show w ∈ W r from ⟨hr, hw.2⟩) (fun _ => (1 : ℝ))).symm
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact (indicator_of_notMem hw _).trans (indicator_of_notMem (mt (@hb r hr w) hw) _).symm
    · filter_upwards [self_mem_nhdsWithin] with r hr using (hi r hr.1).1
    · filter_upwards [self_mem_nhdsWithin] with r hr
      filter_upwards with w
      by_cases hw : w ∈ W r
      · simp only [I, indicator_of_mem hw, indicator_of_mem (hb r hr hw), le_refl]
      · simp only [I, indicator_of_notMem hw, norm_zero, norm_nonneg]
  simp only [hI] at htend
  change Tendsto L (𝓝[Icc t a] a) (𝓝 (L a))
  rw [(h.vertical_gain ht ha).2]
  refine (htend.const_add (L t)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr using (h.vertical_gain ht hr.1).2.symm

/-- The angular cap data suffice with no independent monotonicity or
continuity assumptions on the vertical readings. -/
theorem AllHeights.capReading (h : AllHeights ν t H L) (ht : 0 < t) (hi : Integrable C turn)
    (hc : ∀ᵐ θ ∂turn, Tendsto (fun ε => H ε θ) (𝓝[>] 0) (𝓝 (C θ))) :
    CapReading ν t H C L :=
  ⟨ht, h, hi, Eventually.of_forall (h.tilt_antitone ht), hc, h.vertical_monotone ht,
    fun _ ha => h.vertical_continuous ht ha⟩

/-- The cap identity directly from positive heights and tilted exhaustion. -/
theorem AllHeights.averageAt (h : AllHeights ν t H L) (ht : 0 < t) (hi : Integrable C turn)
    (hc : ∀ᵐ θ ∂turn, Tendsto (fun ε => H ε θ) (𝓝[>] 0) (𝓝 (C θ))) :
    AverageAt L t (mean C) :=
  (h.capReading ht hi hc).averageAt

end UniqueCFT.Geometry.Cone
end

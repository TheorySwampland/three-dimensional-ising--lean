module

public import UniqueCFT.Lattice.Loop.CapMass
public import UniqueCFT.Lattice.FiniteArm.Loss
public import UniqueCFT.Selection.Loop.RadiusBand

/-! At a quiet endpoint the relevant norm is the absolute difference
of retained slope and strip profile. The unsmoothed strip is uniformly
bounded. A bound for the unit secant follows from the polygon loss. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Filter Real QFTModel.Ising3D Entropy.Sweep FiniteArm
open scoped Topology

variable {ν : CriticalState} {P : AngularProfile} {C δ K : ℝ} {t : ℕ → ℝ}

def slopeGap (ν : CriticalState) (p C ε y : ℝ) :=
  cutSlope ν (retainedMask p C ε) y - pairLog (planeEntropy ν) y

def slopeError (ν : CriticalState) (P : AngularProfile) (C : ℝ) (t : ℕ → ℝ)
    (ij : ℕ × ℕ) :=
  ∫ s, |slopeGap ν P.p C (P.scale ij.1) (t ij.2 + s)| ∂timeMeasure P.α

structure RetainedLimit (ν : CriticalState) (P : AngularProfile) (C : ℝ)
    (t : ℕ → ℝ) : Prop where
  reserve : Reserve P.p C P.η
  exponent : P.p ≤ 1/12
  error : Tendsto (slopeError ν P C t) iteratedTail (𝓝 0)

theorem pair_integrable (ν : CriticalState) {α : ℝ} (hα : 0 < α) (u : ℝ) :
    Integrable (fun s => pairLog (planeEntropy ν) (u+s)) (timeMeasure α) := by
  have := timeMeasure.probability hα
  obtain ⟨D,_,hd⟩ := planePairLog_bounds ν
  exact Integrable.of_bound (((pair_continuous (planeStripEntropy ν)).measurable.comp
    (measurable_const.add measurable_id')).aestronglyMeasurable) D
    (Eventually.of_forall fun _ => (Real.norm_of_nonneg (hd _).1).trans_le (hd _).2)

theorem slopeGap_integrable (ν : CriticalState) (hr : Reserve P.p C P.η) (i : ℕ) (u : ℝ) :
    Integrable (fun s => slopeGap ν P.p C (P.scale i) (u+s)) (timeMeasure P.α) :=
  Integrable.sub' ((timeMeasure.integrable_iff P.kernel _).mpr
    ((hr.retained (P.admissible i)).slope_weighted ν P.kernel u)) (pair_integrable ν P.kernel u)

theorem slopeGap_weighted (ν : CriticalState) (hr : Reserve P.p C P.η) (i : ℕ) (u : ℝ) :
    Weighted P.α (fun y => |slopeGap ν P.p C (P.scale i) y|) u :=
  (timeMeasure.integrable_iff P.kernel _).mp (slopeGap_integrable ν hr i u).abs

theorem reading_difference (ν : CriticalState) (hr : Reserve P.p C P.η) (t : ℕ → ℝ)
    (ij : ℕ × ℕ) :
    |retainedReading ν P.α P.p C (P.scale ij.1) (t ij.2) - pairReading ν P.α (t ij.2)| ≤
      slopeError ν P C t ij := by
  have hi := (hr.retained (P.admissible ij.1)).slope_weighted ν P.kernel (t ij.2)
  unfold retainedReading cutReading pairReading slopeError slopeGap
  rw [← timeMeasure.smooth P.kernel, ← timeMeasure.smooth P.kernel,
    ← integral_sub ((timeMeasure.integrable_iff P.kernel _).mpr hi)
      (pair_integrable ν P.kernel _)]
  exact abs_integral_le_integral_abs

theorem RetainedLimit.bounded (h : RetainedLimit ν P C t) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ ij in iteratedTail,
      retainedReading ν P.α P.p C (P.scale ij.1) (t ij.2) ≤ B := by
  obtain ⟨D,hD⟩ := plane_smoothed_pair_bound ν P.kernel
  have hp : 0 ≤ D := (hD 0).1.trans (hD 0).2
  refine ⟨D+1, by positivity, ?_⟩
  filter_upwards [h.error.eventually (gt_mem_nhds zero_lt_one)] with ij hj
  have hl := (le_abs_self _).trans (reading_difference ν h.reserve t ij)
  have hu : pairReading ν P.α (t ij.2) ≤ D := (hD _).2
  linarith only [hl,hu,show slopeError ν P C t ij < 1 from hj]

theorem RetainedLimit.arm_bounded (h : RetainedLimit ν P C t)
    (hl : PolygonLoss ν P.α P.p C P.η δ K) (hd : 0 < δ) (hk : 0 ≤ K) :
    ∃ B : ℝ, ∀ᶠ ij in iteratedTail, armReading ν P.α 1 (t ij.2) ≤ B := by
  obtain ⟨B,hB,hu⟩ := h.bounded
  refine ⟨B + K*(1+2*B), ?_⟩
  filter_upwards [hu] with ij hj
  have he := P.admissible ij.1
  have hx := (h.reserve.retained he).reading_le ν P.kernel zero_lt_one le_rfl (t ij.2)
  have hy := hl _ he (t ij.2)
  have hz := (h.reserve.base_le ν P.kernel he (t ij.2)).trans
    (mul_le_mul_of_nonneg_left hj two_pos.le)
  have hw := mul_le_mul_of_nonneg_left (add_le_add_right hz 1)
    (mul_nonneg hk (rpow_nonneg he.1.le δ))
  have hv := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hk (rpow_le_one he.1.le (he.2.trans h.reserve.small.le) hd.le))
    (show 0 ≤ 1+2*B by positivity)
  rw [div_one] at hx
  exact hx.trans (add_le_add hj (hy.trans (hw.trans hv)))

end UniqueCFT.Selection.Loop
end

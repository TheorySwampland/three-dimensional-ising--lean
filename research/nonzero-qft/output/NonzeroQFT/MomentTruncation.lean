module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith

/-! Weak convergence of expectations under a uniform second moment estimate. -/

public section
noncomputable section
namespace NonzeroQFT

open Filter MeasureTheory
open scoped BoundedContinuousFunction Topology

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private def clip (R t : ℝ) : ℝ := min (max (-R) t) R

private lemma abs_clip_error (t : ℝ) {R : ℝ} (hR : 0 < R) :
    |t - clip R t| ≤ t ^ 2 / R := by
  apply (le_div_iff₀ hR).2
  unfold clip
  by_cases hlo : t ≤ -R
  · rw [max_eq_left hlo, min_eq_left (by linarith), abs_of_nonpos (by linarith)]
    nlinarith [sq_nonneg (2 * t + R), sq_nonneg R]
  · rw [max_eq_right (le_of_not_ge hlo)]
    by_cases hhi : t ≤ R
    · simp [min_eq_left hhi, sq_nonneg]
    · rw [min_eq_right (le_of_not_ge hhi), abs_of_nonneg (by linarith)]
      nlinarith [sq_nonneg (2 * t - R), sq_nonneg R]

private def clippedObservable {g : X → ℝ} (hg : Continuous g) {R : ℝ} (hR : 0 < R) :
    X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => clip R (g x), (continuous_const.max hg).min continuous_const⟩ (2 * R) (by
      intro x y
      have hb (z : X) : -R ≤ clip R (g z) ∧ clip R (g z) ≤ R :=
        ⟨le_min (le_max_left _ _) (by linarith), min_le_right _ _⟩
      change |clip R (g x) - clip R (g y)| ≤ 2 * R
      exact abs_le.mpr ⟨by linarith [(hb x).1, (hb y).2], by linarith [(hb x).2, (hb y).1]⟩)

/-- Clipping a continuous observable to the interval from `-R` to `R` changes its
expectation by at most its second moment divided by `R`. -/
private lemma dist_integral_clip_le {g : X → ℝ} (hg : Continuous g) {R : ℝ} (hR : 0 < R)
    (law : ProbabilityMeasure X) (hsq : Integrable (fun x => g x ^ 2) law.toMeasure) :
    dist (∫ x, g x ∂law.toMeasure) (∫ x, clippedObservable hg hR x ∂law.toMeasure) ≤
      (∫ x, g x ^ 2 ∂law.toMeasure) / R := by
  have hi := ((memLp_two_iff_integrable_sq hg.measurable.aestronglyMeasurable).2 hsq).integrable
    (by norm_num)
  have hc := (clippedObservable hg hR).integrable law.toMeasure
  rw [Real.dist_eq, ← integral_sub hi hc]
  calc
    _ ≤ ∫ x, |g x - clippedObservable hg hR x| ∂law.toMeasure := abs_integral_le_integral_abs
    _ ≤ ∫ x, g x ^ 2 / R ∂law.toMeasure :=
      integral_mono (hi.sub hc).abs (hsq.div_const R) (fun x => abs_clip_error (g x) hR)
    _ = _ := integral_div _ _

/-- Uniform control of the second moments on the sequence and the limit turns weak
convergence into convergence of expectations for an unbounded continuous observable. -/
theorem tendsto_integral_of_sq_bounds {laws : ℕ → ProbabilityMeasure X}
    {law : ProbabilityMeasure X} {g : X → ℝ} {C : ℝ}
    (hweak : Tendsto laws atTop (𝓝 law)) (hg : Continuous g)
    (hlim : Integrable (fun x => g x ^ 2) law.toMeasure ∧
      ∫ x, g x ^ 2 ∂law.toMeasure ≤ C)
    (hseq : ∀ j, Integrable (fun x => g x ^ 2) (laws j).toMeasure ∧
      ∫ x, g x ^ 2 ∂(laws j).toMeasure ≤ C) :
    Tendsto (fun j => ∫ x, g x ∂(laws j).toMeasure) atTop (𝓝 (∫ x, g x ∂law.toMeasure)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨R, hR⟩ := exists_gt (max (3 * C / ε) 0)
  have hpos : 0 < R := (le_max_right _ _).trans_lt hR
  have hsmall : C / R < ε / 3 := by
    have h := (div_lt_iff₀ hε).mp ((le_max_left _ _).trans_lt hR)
    apply (div_lt_iff₀ hpos).mpr
    linarith
  let b := clippedObservable hg hpos
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak b
  filter_upwards [Metric.tendsto_nhds.mp ht (ε / 3) (by linarith)] with j hj
  have h₁ := (dist_integral_clip_le hg hpos (laws j) (hseq j).1).trans
    (div_le_div_of_nonneg_right (hseq j).2 hpos.le)
  have h₂ := (dist_integral_clip_le hg hpos law hlim.1).trans
    (div_le_div_of_nonneg_right hlim.2 hpos.le)
  change dist (∫ x, b x ∂(laws j).toMeasure) (∫ x, b x ∂law.toMeasure) < ε / 3 at hj
  change dist (∫ x, g x ∂(laws j).toMeasure) (∫ x, b x ∂(laws j).toMeasure) ≤ C / R at h₁
  change dist (∫ x, g x ∂law.toMeasure) (∫ x, b x ∂law.toMeasure) ≤ C / R at h₂
  rw [dist_comm] at h₂
  refine (dist_triangle4 _ (∫ x, b x ∂(laws j).toMeasure) (∫ x, b x ∂law.toMeasure) _).trans_lt ?_
  linarith

end NonzeroQFT

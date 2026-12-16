module

public import UniqueCFT.Entropy.Loop.ForcePressure
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic.Linarith

/-! Circular root windows with a uniformly distributed center relative
to the root. Using a single unit disk as the sample space couples all
radii and gives almost sure exhaustion of the lattice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.TwoSided

open Set MeasureTheory Filter Metric ProbabilityTheory
open scoped Topology

/-- Normalized center displacement in lattice coordinates. -/
def centerLaw : Measure ℂ := ProbabilityTheory.cond volume (ball (0 : ℂ) 1)

instance centerLaw_probability : IsProbabilityMeasure centerLaw :=
  cond_isProbabilityMeasure_of_finite
    (measure_ball_pos volume (0 : ℂ) zero_lt_one).ne'
    measure_ball_lt_top.ne

theorem centerLaw_mem : ∀ᵐ c ∂centerLaw, ‖c‖ < 1 := by
  have h : ∀ᵐ c ∂centerLaw, c ∈ ball (0 : ℂ) 1 := ae_cond_mem measurableSet_ball
  simpa only [mem_ball, dist_zero_right] using h

def circleWindow (n : ℕ) (c : ℂ) : Finset Site :=
  sites (1, 0) (ball ((n : ℂ) * c) n)

theorem mem_circleWindow (n : ℕ) (c : ℂ) (i : Site) :
    i ∈ circleWindow n c ↔ ‖embed i - (n : ℂ) * c‖ < n := by
  rw [circleWindow, mem_sites isBounded_ball, mem_ball, dist_eq_norm]
  simp [position]

theorem measurable_circleWindow (n : ℕ) : Measurable (circleWindow n) := by
  apply measurable_finset_iff.mpr
  intro i
  simp only [mem_circleWindow]
  exact measurableSet_setOfPred.mp (measurableSet_lt
    (measurable_const.sub (measurable_const.mul measurable_id')).norm measurable_const)

theorem circleWindow_radius {n : ℕ} {c : ℂ} (hc : ‖c‖ < 1)
    {i : Site} (hi : i ∈ circleWindow n c) : ‖embed i‖ ≤ 2 * (n : ℝ) := by
  have h := (norm_le_norm_sub_add (embed i) ((n : ℂ) * c))
  have hu := (mem_circleWindow _ _ _).mp hi
  rw [norm_mul, Complex.norm_natCast] at h
  linarith only [h, hu, mul_le_of_le_one_right (Nat.cast_nonneg n) hc.le]

theorem circleWindow_exhaust {c : ℂ} (hc : ‖c‖ < 1) :
    Tendsto (fun n => circleWindow n c) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro K
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * (1 - ‖c‖)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hc)
  have hh : ∀ᶠ n : ℕ in atTop, ∀ i ∈ K, ‖embed i‖ < (n : ℝ) * (1 - ‖c‖) := by
    apply (eventually_all_finset K).mpr
    intro i _
    exact ht.eventually (eventually_gt_atTop _)
  filter_upwards [hh] with n hn
  intro i hi
  rw [mem_circleWindow]
  apply (norm_sub_le _ _).trans_lt
  rw [norm_mul, Complex.norm_natCast]
  linarith only [hn i hi]

end UniqueCFT.Entropy.Sweep.TwoSided
end

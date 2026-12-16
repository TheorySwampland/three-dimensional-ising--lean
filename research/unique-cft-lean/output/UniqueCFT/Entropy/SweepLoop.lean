module

public import UniqueCFT.Entropy.SweepGap
public import UniqueCFT.Entropy.SweepExterior
public import UniqueCFT.Entropy.TubeDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Closing a circular sweep. The two entropy increments need not be
identified by symmetry: their areas add up to the area of the annulus.
All information terms involve a common random lattice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Set Metric
variable {S : Finset Site → ℝ} {r a b : ℝ}

theorem window_closedBall (z : ℂ) (r : ℝ) : Window (closedBall z r) :=
  ⟨measurableSet_closedBall, isBounded_closedBall⟩

theorem area_closedBall (z : ℂ) (hr : 0 ≤ r) :
    volume.real (closedBall z r) = Real.pi * r^2 := by
  rw [← area_ball z hr, measureReal_def, measureReal_def, Complex.volume_ball,
    Complex.volume_closedBall]

theorem average_annulus (hb : SiteBound S b) (hr : 0 < r) :
    average S (longTube r 1 ∪ longTube r (-1)) = average S (ball 0 (3*r) \ ball 0 r) := by
  rw [longTube_union hr]
  have hw := window_ball 0 (3*r)
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 (3*r) := closedBall_subset_ball (by linarith)
  apply average_eq_of_inclusion_area hb (hw.sdiff (window_closedBall 0 r))
    (hw.sdiff (window_ball 0 r)) (sdiff_subset_sdiff_right ball_subset_closedBall)
  rw [measureReal_sdiff hsub measurableSet_closedBall hw.bounded.measure_lt_top.ne,
    measureReal_sdiff (ball_subset_closedBall.trans hsub) measurableSet_ball hw.bounded.measure_lt_top.ne,
    area_ball _ hr.le, area_closedBall _ hr.le]

theorem area_two_sweeps (hr : 0 < r) :
    volume.real (longTube r 1 \ shortTube r 1) +
    volume.real (longTube r (-1) \ shortTube r (-1)) = 8 * Real.pi * r^2 := by
  have h₁ := window_longTube r 1
  have h₂ := window_longTube r (-1)
  have h₃ := window_shortTube r 1
  have h₄ := window_shortTube r (-1)
  have hv := measureReal_union_add_inter (μ := volume) h₂.measurable
    h₁.bounded.measure_lt_top.ne h₂.bounded.measure_lt_top.ne
  rw [longTube_union hr, longTube_inter hr,
    measureReal_union (shortTube_disjoint hr) h₄.measurable h₃.bounded.measure_lt_top.ne
      h₄.bounded.measure_lt_top.ne,
    measureReal_sdiff (closedBall_subset_ball (show r < 3*r by linarith)) measurableSet_closedBall
      isBounded_ball.measure_lt_top.ne,
    area_closedBall _ hr.le, area_ball _ (by linarith : 0 ≤ 3*r)] at hv
  rw [measureReal_sdiff (shortTube_subset_longTube _ _) h₃.measurable h₁.bounded.measure_lt_top.ne,
    measureReal_sdiff (shortTube_subset_longTube _ _) h₄.measurable h₂.bounded.measure_lt_top.ne]
  linarith only [hv]

theorem longTube_cost_le (h : Submodular S) (hs : TranslationInvariant S) (hb : SiteBound S b)
    (hr : 0 < r) (hg : ContinuousAt (rootMean S) r) (ha : |a| = 1) :
    average S (longTube r a) - average S (shortTube r a) ≤
      volume.real (longTube r a \ shortTube r a) * rootMean S r := by
  have hx := real_mem_quarter hr ha a
  exact connected_sweep_le h hs hb hr hg (arc_preconnected hr ha)
    (window_longTube _ _) (window_shortTube _ _) (shortTube_subset_longTube _ _)
    (Or.inl (Or.inl hx)) (ball_subset_swept _ hx)

/-- The closed-loop estimate with both information costs still present.
The only analytic input is continuity of the monotone rooted increment
at this radius. -/
theorem disk_loop_le (h : Submodular S) (hs : TranslationInvariant S) (hb : SiteBound S b)
    (hr : 0 < r) (hg : ContinuousAt (rootMean S) r) :
    diskCost S (3*r) + diskCost S r ≤ 4*r * deriv (diskCost S) r +
      mutualCost S (shortTube r 1) (shortTube r (-1)) +
      exteriorCost S (ball 0 r) (ball 0 (3*r)) := by
  have h₁ := longTube_cost_le h hs hb hr hg abs_one
  have h₂ := longTube_cost_le h hs hb hr hg (show |(-1 : ℝ)| = 1 by norm_num)
  have h₃ := add_le_add h₁ h₂
  rw [← add_mul, area_two_sweeps hr] at h₃
  have hu := average_submodular h (window_longTube r 1) (window_longTube r (-1))
  rw [longTube_inter hr, average_annulus hb hr] at hu
  rw [(diskCost_hasDerivAt h hs hb hr hg).deriv]
  unfold diskCost mutualCost exteriorCost
  linarith only [h₃,hu]

/-- Both short arcs fit into a single concentric separation test. -/
theorem shortTube_mutual_le (he : ExteriorMonotone S) (hr : 0 < r) :
    mutualCost S (shortTube r 1) (shortTube r (-1)) ≤
      exteriorCost S (ball (separationCenter r) (17*r)) (ball (separationCenter r) (69*r/4)) :=
  mutualCost_le_exteriorCost he (window_shortTube _ _) (window_shortTube _ _)
    (window_ball _ _) (window_ball _ _) (shortTube_subset_ball hr)
    (ball_subset_ball (by linarith))
    (Set.disjoint_left.mpr fun _ hz => shortTube_outside_ball hr hz)

end UniqueCFT.Entropy.Sweep
end

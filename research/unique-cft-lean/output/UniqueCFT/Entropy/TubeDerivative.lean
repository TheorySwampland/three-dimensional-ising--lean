module

public import UniqueCFT.Entropy.TubeStrip
public import UniqueCFT.Entropy.SweepCompare
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Differentiation by shrinking the annulus. Both first variations use
exactly the same orientation-averaged rooted increment. No ordering of
points on a random circle, differentiable boundary parametrization, or
independent direction of the lattice is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Filter Metric Set
open scoped Topology
variable {S : Finset Site → ℝ} {b r t δ u v : ℝ}

/-- A margin linear in the shell thickness suffices for each fixed radius. -/
def margin (r t : ℝ) : ℝ := (1 + 4 * r * (r + 1)) * t

private theorem tendsto_margin {α : Type*} {l : Filter α} {f : α → ℝ}
    (r : ℝ) (hf : Tendsto f l (𝓝 0)) : Tendsto (fun x => margin r (f x)) l (𝓝 0) := by
  simpa [margin] using hf.const_mul (1 + 4 * r * (r + 1))

private theorem eventually_thin {α : Type*} {l : Filter α} {f : α → ℝ}
    (hr : 0 < r) (hf : Tendsto f l (𝓝 0)) (hp : ∀ᶠ x in l, 0 ≤ f x) :
    ∀ᶠ x in l, Thin r (f x) (margin r (f x)) := by
  have hm := tendsto_margin r hf
  filter_upwards [hp, hm.eventually (eventually_lt_nhds hr),
    hm.eventually (eventually_lt_nhds zero_lt_one)] with x hx hδ h1
  refine ⟨hx, ?_, hδ, ?_⟩
  · unfold margin
    exact le_mul_of_one_le_left hx (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (by norm_num) hr.le) (by linarith)))
  · apply (mul_le_mul_of_nonneg_right (add_le_add_right h1.le r)
      (mul_nonneg (mul_nonneg (by norm_num) hr.le) hx)).trans
    unfold margin
    exact le_of_eq (by ring)

theorem Thin.disk_slope_bounds (ht : Thin r t δ)
    (h : Submodular S) (hs : TranslationInvariant S) (hb : SiteBound S b)
    (hu : r - t ≤ u) (hv : v ≤ r + t) (huv : u < v) :
    Real.pi * (u + v) * rootMean S (r + δ) ≤ slope (diskCost S) u v ∧
    slope (diskCost S) u v ≤ Real.pi * (u + v) * rootMean S (r - δ) := by
  have h1 := ht.inner_pos.le.trans hu
  have h2 := ht.average_bounds h hs hb (window_ball 0 u) (window_ball 0 v)
    (ball_subset_ball huv.le) (ball_subset_ball hu) (ball_subset_ball hv)
  rw [measureReal_sdiff (ball_subset_ball huv.le) measurableSet_ball
    isBounded_ball.measure_lt_top.ne, area_ball _ (h1.trans huv.le), area_ball _ h1] at h2
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr huv), div_le_iff₀ (sub_pos.mpr huv)]
  unfold diskCost
  constructor <;> linarith only [h2.1,h2.2]

theorem Thin.tube_slope_bounds (ht : Thin r t δ)
    (h : Submodular S) (hs : TranslationInvariant S) (hb : SiteBound S b) (hp : 0 < t) :
    2 * r * rootMean S (r + δ) ≤ slope (cost S r) 0 t ∧
    slope (cost S r) 0 t ≤ 2 * r * rootMean S (r - δ) := by
  have h1 := ht.average_bounds h hs hb (window_ball 0 r) (window_tube r 0 t)
    (ball_subset_tube r hp.le) (ball_subset_ball (sub_le_self _ hp.le)) (tube_subset_ball r hp.le)
  rw [area_tube_shell ht.radius_pos.le hp.le] at h1
  rw [slope_def_field, cost_zero, sub_zero, le_div_iff₀ hp, div_le_iff₀ hp]
  unfold cost diskCost
  constructor <;> linarith only [h1.1,h1.2]

/-- The derivative of disk entropy is circumference times the root mean
at every positive continuity point of the monotone root mean. -/
theorem diskCost_hasDerivAt (h : Submodular S) (hs : TranslationInvariant S) (hb : SiteBound S b)
    (hr : 0 < r) (hc : ContinuousAt (rootMean S) r) :
    HasDerivAt (diskCost S) (2 * Real.pi * r * rootMean S r) r := by
  have hy : Tendsto (fun y : ℝ => y) (𝓝[≠] r) (𝓝 r) := nhdsWithin_le_nhds
  have ht : Tendsto (fun y => |y - r|) (𝓝[≠] r) (𝓝 0) := by
    simpa using (hy.sub_const r).abs
  have hd := tendsto_margin r ht
  have h₁ : Tendsto (fun y => rootMean S (r + margin r |y-r|)) (𝓝[≠] r) (𝓝 (rootMean S r)) :=
    hc.tendsto.comp (by simpa using hd.const_add r)
  have h₂ : Tendsto (fun y => rootMean S (r - margin r |y-r|)) (𝓝[≠] r) (𝓝 (rootMean S r)) :=
    hc.tendsto.comp (by simpa using hd.const_sub r)
  have h₃ : Tendsto (fun y => Real.pi * (r+y)) (𝓝[≠] r) (𝓝 (2 * Real.pi * r)) := by
    convert! (hy.const_add r).const_mul Real.pi using 2
    ring
  have he : ∀ᶠ y in 𝓝[≠] r,
      Real.pi * (r+y) * rootMean S (r + margin r |y-r|) ≤ slope (diskCost S) r y ∧
      slope (diskCost S) r y ≤ Real.pi * (r+y) * rootMean S (r - margin r |y-r|) := by
    filter_upwards [eventually_thin hr ht (Eventually.of_forall fun _ => abs_nonneg _),
      self_mem_nhdsWithin] with y hthin hne
    rcases lt_or_gt_of_ne (show y ≠ r from hne) with hlt | hgt
    · rw [slope_comm, add_comm r y]
      exact hthin.disk_slope_bounds h hs hb (by linarith [neg_le_abs (y-r)])
        (le_add_of_nonneg_right (abs_nonneg _)) hlt
    · exact hthin.disk_slope_bounds h hs hb (sub_le_self _ (abs_nonneg _))
        (by linarith [le_abs_self (y-r)]) hgt
  exact hasDerivAt_iff_tendsto_slope.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' (h₃.mul h₁) (h₃.mul h₂)
      (he.mono fun _ h => h.1) (he.mono fun _ h => h.2))

/-- The right derivative at the beginning of a straight sweep is the
diameter times exactly the same root mean. -/
theorem cost_hasDerivWithinAt (h : Submodular S) (hs : TranslationInvariant S) (hb : SiteBound S b)
    (hr : 0 < r) (hc : ContinuousAt (rootMean S) r) :
    HasDerivWithinAt (cost S r) (2 * r * rootMean S r) (Ici 0) 0 := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hd := tendsto_margin r ht
  have h₁ : Tendsto (fun t => rootMean S (r + margin r t)) (𝓝[>] 0) (𝓝 (rootMean S r)) :=
    hc.tendsto.comp (by simpa using hd.const_add r)
  have h₂ : Tendsto (fun t => rootMean S (r - margin r t)) (𝓝[>] 0) (𝓝 (rootMean S r)) :=
    hc.tendsto.comp (by simpa using hd.const_sub r)
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have he := (eventually_thin hr ht (hp.mono fun _ ht => ht.le)).and hp
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (h₁.const_mul (2*r)) (h₂.const_mul (2*r))
    (he.mono fun _ ht => (ht.1.tube_slope_bounds h hs hb ht.2).1)
    (he.mono fun _ ht => (ht.1.tube_slope_bounds h hs hb ht.2).2)

theorem ae_continuousAt_rootMean (h : Submodular S) (hb : SiteBound S b) :
    ∀ᵐ r ∂volume, ContinuousAt (rootMean S) r :=
  ae_iff.mpr ((rootMean_antitone h hb).countable_not_continuousAt.measure_zero _)

/-- The two first variations agree up to the universal factor π. -/
theorem ae_disk_tube_derivatives (h : Submodular S) (hs : TranslationInvariant S)
    (hb : SiteBound S b) :
    ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      HasDerivAt (diskCost S) (2 * Real.pi * r * rootMean S r) r ∧
      HasDerivWithinAt (cost S r) (deriv (diskCost S) r / Real.pi) (Ici 0) 0 := by
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [ae_continuousAt_rootMean h hb] with r hc hr
  have hd := diskCost_hasDerivAt h hs hb hr hc
  refine ⟨hd,?_⟩
  rw [hd.deriv, div_eq_iff Real.pi_ne_zero |>.mpr
    (show 2 * Real.pi * r * rootMean S r = 2 * r * rootMean S r * Real.pi by ring)]
  exact cost_hasDerivWithinAt h hs hb hr hc

end UniqueCFT.Entropy.Sweep
end

module

public import NonGaussianQFT.Grid.CompareBox
public import NonGaussianQFT.Grid.Survival

/-! Transport the comparison of marked trials to the infinite-volume
surviving correlation. No convergence of the folded law is required. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

open Filter
open scoped Topology

theorem tendsto_survival_box (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν)
    (W : Finset Site) (x y : Site) :
    Tendsto (fun r => survival (box r) W x y) atTop (𝓝 (survivalLimit W x y)) :=
  tendsto_survival_of_exhaustion ν h (D := box) eventually_subset_box W x y

private theorem tendsto_pin_sum (ν : CriticalState) (i : Fin 3) (W : Finset Site) :
    Tendsto (fun r => 2 * ∑ w ∈ W, G (box r) w (reflectSite i w)) atTop
      (𝓝 (2 * ∑ w ∈ W, spinCorrelation ν (reflectSite i w - w))) :=
  (tendsto_finsetSum W fun w _ => tendsto_G_box ν w (reflectSite i w)).const_mul 2

/-- A strict upper bound on the limiting comparison controls the finite
pin-and-avoid event in every sufficiently large box. -/
theorem attached_avoid_eventually_lt (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν)
    (i : Fin 3) {W : Finset Site} {x : Site} {C : ℝ}
    (hw : ∀ w ∈ W, 0 < w i) (hx : 0 < x i)
    (hC : survivalLimit W x (reflectSite i x) + spinCorrelation ν (reflectSite i x - x) *
      (2 * ∑ w ∈ W, spinCorrelation ν (reflectSite i w - w)) < C) :
    ∀ᶠ r in atTop, attached r i (fun A => if x ∈ A ∧ Disjoint A W then 1 else 0) < C := by
  have ht := (tendsto_survival_box ν h W x (reflectSite i x)).add
    ((tendsto_G_box ν x (reflectSite i x)).mul (tendsto_pin_sum ν i W))
  filter_upwards [eventually_subset_box W, eventually_subset_box {x},
    ht.eventually_lt_const hC] with r hW hX hr
  exact (attached_avoid_le r i hW hw (Finset.singleton_subset_iff.mp hX) hx).trans_lt hr

/-- Move an endpoint opposite a fixed set of marks. Both ordinary
correlations and the surviving correlations pass to their box limits. -/
theorem survivalLimit_move (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν)
    (i : Fin 3) {W : Finset Site} {x y z : Site}
    (hw : ∀ w ∈ W, 0 < w i) (hx : 0 < x i) (hy : 0 < y i) (hz : 0 < z i) :
    |survivalLimit W x (reflectSite i y) - survivalLimit W x (reflectSite i z)| ≤
      Real.sqrt (spinCorrelation ν (reflectSite i x - x) *
        (spinCorrelation ν (reflectSite i y - y) + spinCorrelation ν (reflectSite i z - z) -
          2 * spinCorrelation ν (reflectSite i z - y))) +
        (spinCorrelation ν (reflectSite i y - x) + spinCorrelation ν (reflectSite i z - x)) *
          (2 * ∑ w ∈ W, spinCorrelation ν (reflectSite i w - w)) := by
  have hs (a : Site) := tendsto_survival_box ν h W x (reflectSite i a)
  have hg (a b : Site) := tendsto_G_box ν a (reflectSite i b)
  have hq := ((hg y y).add (hg z z)).sub ((hg y z).const_mul 2)
  have he := ((hg x y).add (hg x z)).mul (tendsto_pin_sum ν i W)
  refine le_of_tendsto_of_tendsto (((hs y).sub (hs z)).abs)
    (((hg x x).mul hq).sqrt.add he) ?_
  filter_upwards [eventually_subset_box W, eventually_subset_box {x, y, z}] with r hW hr
  exact survival_move r i hW hw (hr (by simp)) (hr (by simp)) (hr (by simp)) hx hy hz

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid
end

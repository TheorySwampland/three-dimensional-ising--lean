module

public import StressTensor.Pointwise.Direction

/-! Pass from uniform holomorphic sections along the finitely many cuts
to joint real analyticity, for an arbitrary continuous scalar entry.
The ordered chart and analytic pullback are those of Ising I. -/

@[expose] public section
noncomputable section
namespace StressTensor.Pointwise

open Filter Metric QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (analyticAt_of_bounded_coordinate_sections analyticAt_of_cutIncrementEquiv
   cutIncrementEquiv cutIncrementEquiv_update)
open scoped Topology

theorem analytic_of_cut {n : ℕ} {F : Config 2 n → ℝ} {x : Config 2 n}
    (rank : Fin 3 → Equiv.Perm (Fin n)) (hc : ∀ᶠ y in 𝓝 x, ContinuousAt F y)
    (hs : ∀ p, CutSection F x p rank) : AnalyticAt ℝ F x := by
  unfold CutSection at hs
  choose δ hδ B hB H using hs
  let chart (u : (Fin 3 × Fin n) → ℝ) := x + cutIncrementEquiv rank u
  have hchart : Continuous chart := continuous_const.add (cutIncrementEquiv rank).continuous
  have hzero : chart 0 = x := by simp [chart]
  have hnear := hc.and (eventually_all.mpr H)
  rw [← hzero] at hnear
  obtain ⟨s, hs, hmap⟩ := nhds_basis_closedBall.mem_iff.mp
    (hchart.continuousAt.preimage_mem_nhds hnear)
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hsmall (p) : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < δ p / 2 :=
    (eventually_lt_nhds (half_pos (hδ p))).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, hr, hrs, hrδ⟩ := (hpos.and (((eventually_lt_nhds hs).filter_mono
    nhdsWithin_le_nhds).and (eventually_all.mpr hsmall))).exists
  apply analyticAt_of_cutIncrementEquiv rank
  refine analyticAt_of_bounded_coordinate_sections hr
    (Finset.sum_nonneg (s := Finset.univ) (f := B) fun p _ => hB p) ?_ ?_
  · intro u hu
    have hy := hmap (Metric.closedBall_subset_closedBall hrs.le hu)
    exact (hy.1.comp hchart.continuousAt).continuousWithinAt
  intro p u hu
  have hm : Function.update u p 0 ∈ closedBall 0 s := by
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hs.le]
    intro q
    by_cases he : q = p
    · subst q
      simpa only [Function.update_self, norm_zero] using hs.le
    rw [Function.update_of_ne he]
    exact ((norm_le_pi_norm u q).trans hu).trans hrs.le
  obtain ⟨G, hG, hbound, htrace⟩ := (hmap hm).2 p
  have h2 : 2 * r ≤ δ p := by linarith only [hrδ p]
  refine ⟨G, hG.mono (ball_subset_ball h2), fun z hz =>
    (hbound z (ball_subset_ball h2 hz)).trans
      (Finset.single_le_sum (f := B) (fun q _ => hB q) (Finset.mem_univ p)), fun t ht => ?_⟩
  have hlt : |t| < δ p := ht.trans_lt (by linarith only [hr, h2])
  rw [htrace t hlt, cutIncrementEquiv_update rank x p u t]

end StressTensor.Pointwise
end

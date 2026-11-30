module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Magnetization

/-! Localization of a positive kernel by a positive-time Schwartz bump. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom
open scoped Topology

/-- A kernel positive and continuous at `(c, c)` remains positive on the product of the
nonzero sets of a nonnegative Schwartz bump centered at the positive-time point `c`. -/
theorem exists_positiveTime_bump_of_continuousAt {c : Point 2} (hc : 0 < c 0)
    {B : Point 2 × Point 2 → ℝ} (hB : ContinuousAt B (c, c)) (hp : 0 < B (c, c)) :
    ∃ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) ∧
      tsupport (f : Point 2 → ℝ) ⊆ {x | 0 < x 0} ∧ (∀ x, 0 ≤ f x) ∧ 0 < f c ∧
      ∀ x y, f x ≠ 0 → f y ≠ 0 → 0 < B (x, y) := by
  have htime : {x : Point 2 | 0 < x 0} ∈ 𝓝 c :=
    (continuous_apply (0 : Fin 3)).continuousAt (Ioi_mem_nhds hc)
  have hkernel : {z : Point 2 × Point 2 | 0 < B z} ∈ 𝓝 (c, c) :=
    hB (Ioi_mem_nhds hp)
  obtain ⟨rTime, hrTime, hTime⟩ := Metric.mem_nhds_iff.mp htime
  obtain ⟨rKernel, hrKernel, hKernel⟩ := Metric.mem_nhds_iff.mp hkernel
  let r := min rTime rKernel
  have hr : 0 < r := lt_min hrTime hrKernel
  let b : ContDiffBump c := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨b.hasCompactSupport.toSchwartzMap b.contDiff, b.hasCompactSupport, ?_,
    b.nonneg', b.pos_of_mem_ball (Metric.mem_ball_self b.rOut_pos), ?_⟩
  · change tsupport b ⊆ _
    rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball ((half_lt_self hr).trans_le (min_le_left _ _))).trans
      hTime
  · intro x y hx hy
    change x ∈ Function.support b at hx
    change y ∈ Function.support b at hy
    rw [b.support_eq] at hx hy
    have hsub : Metric.ball c b.rOut ⊆ Metric.ball c rKernel :=
      Metric.ball_subset_ball ((half_lt_self hr).le.trans (min_le_right _ _))
    apply hKernel
    rw [← ball_prod_same]
    exact ⟨hsub hx, hsub hy⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit

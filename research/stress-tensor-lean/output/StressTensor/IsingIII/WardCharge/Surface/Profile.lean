module

public import StressTensor.IsingIII.WardCharge.Surface.Profile.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith

/-! The radial derivative of the decreasing cutoff has mass −1 on the
positive half-line. Its shrinking support samples continuous radial data. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Surface

open Filter Set MeasureTheory Metric
open scoped Topology ContDiff

variable {r ε : ℝ} {F : ℝ → ℝ}

private theorem eventually_layer {P : ℝ → Prop} (hP : ∀ᶠ t in 𝓝 r, P t) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (r - ε) (r + ε), P t := by
  obtain ⟨δ, hδ, hs⟩ := nhds_basis_closedBall.mem_iff.mp hP
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with ε hε t ht
  apply hs
  exact closedBall_subset_closedBall (le_of_lt hε) (by rwa [Real.closedBall_eq_Icc])

/-- The radial factor only needs to be continuous near the sphere. -/
theorem eventually_integrableOn_edge (hF : ∀ᶠ t in 𝓝 r, ContinuousAt F t) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, IntegrableOn (fun t => deriv (edge r ε) t * F t) (Ioi 0) := by
  filter_upwards [self_mem_nhdsWithin, eventually_layer hF] with ε hε h
  change 0 < ε at hε
  let f := fun t => deriv (edge r ε) t * F t
  have hs : tsupport f ⊆ Icc (r - ε) (r + ε) := by
    refine closure_minimal ?_ isClosed_Icc
    intro t ht
    by_contra hn
    exact ht (by simp only [f, edge_deriv_zero hε hn, zero_mul])
  have hc : Continuous f := continuous_of_tsupport fun t ht =>
    ((edge_smooth r ε).continuous_deriv (by simp)).continuousAt.mul (h t (hs ht))
  have hcomp : HasCompactSupport f := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs
  exact (hc.integrable_of_hasCompactSupport (μ := volume) hcomp).integrableOn

theorem edge_mass (hε : 0 < ε) (hr : ε ≤ r) :
    IntegrableOn (deriv (edge r ε)) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), deriv (edge r ε) t) = -1 := by
  have hd (t : ℝ) (_ : t ∈ Ici 0) : HasDerivAt (edge r ε) (deriv (edge r ε) t) t :=
    ((edge_smooth r ε).differentiable (by simp) t).hasDerivAt
  have ht : Tendsto (edge r ε) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (r + ε)).mono fun _ h => (edge_right hε h).symm)
  have hi := integrableOn_Ioi_deriv_of_nonpos' hd (fun t _ => edge_deriv_nonpos r hε t) ht
  refine ⟨hi, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht, edge_left hε (sub_nonneg.mpr hr),
    zero_sub]

/-- Once local integrability of the weighted derivative is available,
continuity at the single marked radius suffices. -/
theorem tendsto_edge_of_integrable (hr : 0 < r) (hF : ContinuousAt F r)
    (hi : ∀ᶠ ε : ℝ in 𝓝[>] 0, IntegrableOn (fun t => deriv (edge r ε) t * F t) (Ioi 0)) :
    Tendsto (fun ε : ℝ => ∫ t in Ioi (0 : ℝ), deriv (edge r ε) t * F t)
      (𝓝[>] 0) (𝓝 (-F r)) := by
  refine nhds_basis_closedBall.tendsto_right_iff.mpr fun η hη => ?_
  have hb : ∀ᶠ t in 𝓝 r, |F t - F r| ≤ η := by
    simpa only [mem_closedBall, Real.dist_eq] using
      hF.eventually (show ∀ᶠ x in 𝓝 (F r), x ∈ closedBall (F r) η from closedBall_mem_nhds _ hη)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr),
    hi, eventually_layer hb] with ε hε hlt hI h
  change 0 < ε at hε
  change ε < r at hlt
  obtain ⟨hd, hm⟩ := edge_mass hε hlt.le
  have hc : (∫ t in Ioi (0 : ℝ), deriv (edge r ε) t * F r) = -F r := by
    rw [integral_mul_const, hm, neg_one_mul]
  change Integrable _ (volume.restrict (Ioi (0 : ℝ))) at hI hd
  rw [mem_closedBall, Real.dist_eq, ← hc, ← integral_sub hI (hd.mul_const (F r))]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), |deriv (edge r ε) t| * η := by
      refine integral_mono (hI.sub (hd.mul_const (F r))).abs (hd.abs.mul_const η) ?_
      intro t
      change |deriv (edge r ε) t * F t - deriv (edge r ε) t * F r| ≤ _
      rw [← mul_sub, abs_mul]
      by_cases ht : t ∈ Icc (r - ε) (r + ε)
      · exact mul_le_mul_of_nonneg_left (h t ht) (abs_nonneg _)
      · simp [edge_deriv_zero hε ht]
    _ = η := by
      simp_rw [fun t => abs_of_nonpos (edge_deriv_nonpos r hε t)]
      rw [integral_mul_const, integral_neg, hm, neg_neg, one_mul]

theorem tendsto_edge {r : ℝ} (hr : 0 < r) {F : ℝ → ℝ}
    (hF : ∀ᶠ t in 𝓝 r, ContinuousAt F t) :
    Tendsto (fun ε : ℝ => ∫ t in Ioi (0 : ℝ), deriv (edge r ε) t * F t)
      (𝓝[>] 0) (𝓝 (-F r)) :=
  tendsto_edge_of_integrable hr hF.self_of_nhds (eventually_integrableOn_edge hF)

end StressTensor.IsingIII.WardCharge.Surface
end

module

public import Mathlib.Analysis.Calculus.MeanValue

/-! A continuous field of candidate differentials suffices when all
one-dimensional derivatives are known. The mean value estimate along
a segment is uniform over its direction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Filter Set
open scoped Topology

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A convenient passage from orbit derivatives along every ray
to a Fréchet derivative in the entire spacetime variable. -/
theorem hasFDerivAt_of_lines {f : V → E} {A : V → V →L[ℝ] E}
    (hc : Continuous A)
    (hd : ∀ x v t, HasDerivAt (fun s : ℝ => f (x + s • v)) (A (x + t • v) v) t)
    (x : V) : HasFDerivAt f (A x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, he⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := x)) ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : V) hδ] with v hv
  rw [Metric.mem_ball, dist_zero_right] at hv
  let g := fun t : ℝ => f (x + t • v) - t • A x v
  have hg (t : ℝ) : HasDerivAt g ((A (x + t • v) - A x) v) t := by
    simpa only [sub_apply, one_smul] using
      (hd x v t).fun_sub ((hasDerivAt_id' t).smul_const (A x v))
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖deriv g t‖ ≤ ε * ‖v‖ := by
    have ht' : dist (x + t • v) x < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hv
    have hu := he ht'
    rw [dist_eq_norm] at hu
    rw [(hg t).deriv]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hu.le (norm_nonneg _))
  have hm := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hg t).differentiableAt) hb (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one)
  simp only [g, one_smul, zero_smul, add_zero, sub_zero, norm_one, mul_one] at hm
  rwa [sub_right_comm]

end UniqueCFT.GNS
end

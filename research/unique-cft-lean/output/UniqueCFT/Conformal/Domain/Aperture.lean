module

public import UniqueCFT.Conformal.Domain.HalfPlane

/-! Increasing a real interval makes the weight on that boundary as
close to one as desired on any fixed bounded region. A weight of 9/10
will suffice for graph convergence of the modular cutoffs. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Set Filter Complex Metric
open scoped Real Topology

/-- A single interval controls the angular weights on a whole ball. -/
theorem exists_large_interval (z : ℂ) :
    ∃ R : ℝ, 0 < R ∧ ∀ w ∈ ball z 1,
      |w.re| < R ∧ (toHalf (-R) R w).arg < π / 20 := by
  let f := fun v : ℂ => (1 + v) / (1 - v)
  have hf : ContinuousAt f 0 := by
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simp
  have hf₀ : f 0 = 1 := by simp [f]
  have ha : ContinuousAt (fun v => (f v).arg) 0 :=
    (Complex.continuousAt_arg (by rw [hf₀]; exact Complex.one_mem_slitPlane :
      f 0 ∈ slitPlane)).comp hf
  have he : ∀ᶠ v in 𝓝 (0 : ℂ), (f v).arg < π / 20 :=
    ha.eventually (gt_mem_nhds (by dsimp only; rw [hf₀, arg_one]; positivity))
  obtain ⟨δ, hδ, hnear⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨R, hR⟩ := exists_gt (max (‖z‖ + 1) ((‖z‖ + 1) / δ))
  have hR' : 0 < R := lt_trans (by positivity) ((le_max_left _ _).trans_lt hR)
  refine ⟨R, hR', ?_⟩
  intro w hw
  have hn := norm_lt_of_mem_ball hw
  have he' : f (w / R) = toHalf (-R) R w := by
    rw [toHalf, ofReal_neg, sub_neg_eq_add]
    unfold f
    have hr : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR'.ne'
    rw [← div_self hr, ← add_div, ← sub_div, div_div_div_cancel_right₀ hr, add_comm]
  refine ⟨(abs_re_le_norm w).trans_lt (hn.trans ((le_max_left _ _).trans_lt hR)), ?_⟩
  rw [← he']
  apply hnear
  rw [Metric.mem_ball, dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hR', div_lt_iff₀ hR', mul_comm]
  exact hn.trans ((div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hR))

theorem large_interval_gain {R : ℝ} {z : ℂ} (hR : 0 < R)
    (hz : 0 < z.im) (ha : (toHalf (-R) R z).arg < π / 20) :
    (9 : ℝ) / 10 ≤ 1 - (toHalf (-R) R z).arg / ((π + (toHalf (-R) R z).arg) / 2) := by
  have hθ := Complex.arg_nonneg_iff.mpr
    (toHalf_pos (by linarith : -R < R) hz).le
  rw [le_sub_comm, div_le_iff₀ (by positivity)]
  linarith only [ha, hθ]

end UniqueCFT.Diamond.Domain
end

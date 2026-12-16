module

public import UniqueCFT.Analysis.Modular.Scalar
public import UniqueCFT.Analysis.Modular.Calculus

/-! The real Gaussian multiplier at time zero. Its square-root factor
makes continuity at both spectral endpoints independent of the logarithm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Filter Topology

/-- Gaussian smoothing at zero in the real functional calculus. -/
def zeroWave (s : ℝ) : ℝ :=
  Real.sqrt (s * (1 - s)) * Real.exp (-(logRatio s)^2)

theorem zeroWave_eq (s : ℝ) : (zeroWave s : ℂ) = wave 0 s := by
  simp [zeroWave, wave, Contour.phi]

theorem zeroWave_pos {s : ℝ} (hs : 0 < s) (ht : s < 1) : 0 < zeroWave s :=
  mul_pos (Real.sqrt_pos.mpr (mul_pos hs (sub_pos.mpr ht))) (Real.exp_pos _)

theorem zeroWave_reflect (s : ℝ) : zeroWave (1 - s) = zeroWave s := by
  have he : logRatio (1 - s) = -logRatio s := by
    rw [logRatio, logRatio, sub_sub_cancel, ← Real.log_inv, inv_div]
  rw [zeroWave, zeroWave, he, neg_sq, sub_sub_cancel, mul_comm (1-s)]

@[fun_prop] theorem continuous_zeroWave : Continuous zeroWave := by
  apply continuous_iff_continuousAt.mpr
  intro s
  let g (t : ℝ) := Real.sqrt (t * (1 - t))
  have hg : Continuous g := by unfold g; fun_prop
  by_cases hs : s = 0 ∨ s = 1
  · have hz : g s = 0 := by rcases hs with rfl | rfl <;> simp [g]
    have hw : zeroWave s = 0 := by rw [zeroWave, show Real.sqrt _ = 0 from hz, zero_mul]
    rw [ContinuousAt, hw]
    apply squeeze_zero (fun t => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
      (fun t => mul_le_of_le_one_right (Real.sqrt_nonneg _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))))
    exact hz ▸ hg.continuousAt (x := s)
  · obtain ⟨hs, ht⟩ := not_or.mp hs
    have hp : ContinuousAt logRatio s := by
      have hq : ContinuousAt (fun t : ℝ => (1 - t) / t) s :=
        (continuousAt_const.sub continuousAt_id).div continuousAt_id hs
      exact hq.log (div_ne_zero (sub_ne_zero.mpr (Ne.symm ht)) hs)
    exact hg.continuousAt.mul (Real.continuous_exp.continuousAt.comp (hp.pow 2).neg)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The time-zero field acting on vacuum vectors. -/
def zeroOperator (S : StandardSubspace E) : E →L[ℂ] E := cfc zeroWave (transform S)

theorem zeroOperator_selfAdjoint (S : StandardSubspace E) : IsSelfAdjoint (zeroOperator S) :=
  (cfc_star zeroWave _).symm

end UniqueCFT.Modular
end

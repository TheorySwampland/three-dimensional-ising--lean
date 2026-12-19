module

public import StressTensor.IsingIII.RealTime.Average.Kernel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The conjugation orbit of a smooth time average is smooth even
in operator norm. First estimate the increments on arbitrary vectors,
then use the fundamental theorem of calculus for a norm-continuous
operator-valued integrand. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Average

open Filter MeasureTheory UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain
open scoped InnerProductSpace Topology ContDiff Convolution ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U : OneParameterUnitaryGroup E) (B : E →L[ℂ] E)
    {f : ℝ → ℝ} {x y : E}

def conjugate (t : ℝ) : E →L[ℂ] E := (U.U t).comp (B.comp (U.U (-t)))

theorem conjugate_apply (t : ℝ) (x : E) : conjugate U B t x = orbit U B x t := rfl

theorem conjugate_zero : conjugate U B 0 = B :=
  ContinuousLinearMap.ext (orbit_zero U B)

theorem derivative_apply (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (x : E) (t : ℝ) :
    HasDerivAt (orbit U (op U B hf.continuous hc) x)
      (orbit U (op U B hf.continuous_deriv_one hc.deriv) x t) t := by
  rw [convolution, convolution]
  exact hc.hasDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hf
    ((orbit_continuous U B x).locallyIntegrable (μ := volume)) t

theorem norm_lipschitz (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    LipschitzWith ‖op U B hf.continuous_deriv_one hc.deriv‖₊
      (conjugate U (op U B hf.continuous hc)) := by
  let D := op U B hf.continuous_deriv_one hc.deriv
  refine lipschitzWith_iff_dist_le_mul.mpr fun s t => ?_
  rw [dist_eq_norm, dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg D) (norm_nonneg _))
  intro x
  have hD : ∀ r ∈ (Set.univ : Set ℝ), ‖orbit U D x r‖ ≤ ‖D‖ * ‖x‖ := by
    intro r _
    rw [orbit, norm_orbit]
    exact (D.le_opNorm _).trans_eq (by rw [norm_orbit])
  rw [mul_right_comm]
  exact (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (derivative_apply U B hf hc x r).hasDerivWithinAt) hD
    (Set.mem_univ t) (Set.mem_univ s)

theorem norm_derivative (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (r : ℝ) :
    HasDerivAt (conjugate U (op U B hf.continuous hc))
      (conjugate U (op U B (contDiff_infty_iff_deriv.mp hf).2.continuous hc.deriv) r) r := by
  let D := op U B (contDiff_infty_iff_deriv.mp hf).2.continuous hc.deriv
  have hd : Continuous (conjugate U D) :=
    (norm_lipschitz U B ((contDiff_infty_iff_deriv.mp hf).2.of_le (by simp)) hc.deriv).continuous
  have he : conjugate U (op U B hf.continuous hc) =
      fun s => (∫ t in (0 : ℝ)..s, conjugate U D t) + op U B hf.continuous hc := by
    funext s
    apply ContinuousLinearMap.ext
    intro x
    rw [add_apply, ContinuousLinearMap.intervalIntegral_apply (hd.intervalIntegrable 0 s)]
    change orbit U (op U B hf.continuous hc) x s =
      (∫ t in (0 : ℝ)..s, orbit U D x t) + op U B hf.continuous hc x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => derivative_apply U B (hf.of_le (by simp)) hc x t)
      ((orbit_continuous U D x).intervalIntegrable 0 s), orbit_zero, sub_add_cancel]
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable 0 r)
    hd.aestronglyMeasurable.stronglyMeasurableAtFilter hd.continuousAt).add_const _

theorem norm_smooth (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (conjugate U (op U B hf.continuous hc)) := by
  apply contDiff_infty.mpr
  intro m
  induction m generalizing f with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact (norm_lipschitz U B (hf.of_le (by simp)) hc).continuous
  | succ m ih =>
    have hd := (contDiff_infty_iff_deriv.mp hf).2
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t => (norm_derivative U B hf hc t).differentiableAt, by simp, ?_⟩
    rw [show deriv (conjugate U (op U B hf.continuous hc)) =
        conjugate U (op U B hd.continuous hc.deriv)
      from funext fun t => (norm_derivative U B hf hc t).deriv]
    exact ih hd hc.deriv

theorem norm_regularize (n : ℕ) : ContDiff ℝ ∞ (conjugate U (regularize U B n)) :=
  norm_smooth U B (kernel_smooth n) (kernel_compact n)

/-- For a norm-continuous conjugation orbit the strong average agrees
with the Bochner integral taken in the operator space. -/
theorem op_integral (hB : Continuous (conjugate U B))
    (hf : Continuous f) (hc : HasCompactSupport f) :
    op U B hf hc = ∫ t, f t • conjugate U B (-t) := by
  have hi : Integrable (fun t => f t • conjugate U B (-t)) :=
    (hf.smul (hB.comp continuous_id.neg)).integrable_of_hasCompactSupport hc.smul_right
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.integral_apply hi, op_apply]
  simp only [smul_apply, conjugate_apply, orbit, neg_neg]

theorem norm_tendsto (hB : Continuous (conjugate U B)) :
    Tendsto (regularize U B) atTop (𝓝 B) := by
  have h := ContDiffBump.convolution_tendsto_right_of_continuous
    (μ := volume) (φ := bump) radius_tendsto hB 0
  rw [conjugate_zero] at h
  refine h.congr fun n => ?_
  rw [regularize, op_integral U B hB, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, zero_sub, kernel]

theorem norm_tendsto_op (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Tendsto (regularize U (op U B hf.continuous hc)) atTop (𝓝 (op U B hf.continuous hc)) :=
  norm_tendsto U _ (norm_smooth U B hf hc).continuous

end StressTensor.IsingIII.RealTime.Average
end

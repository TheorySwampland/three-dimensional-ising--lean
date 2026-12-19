module

public import StressTensor.IsingIII.RealTime.Average.Smooth
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-! Positive even normalized time tests on shrinking intervals. Averaging
with these tests gives uniformly bounded, smooth-domain preserving
operators converging strongly together with their adjoints. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Average

open Filter MeasureTheory UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain
open scoped InnerProductSpace Topology ContDiff Convolution ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U : OneParameterUnitaryGroup E) (B : E →L[ℂ] E)
    {f : ℝ → ℝ} {x y : E}

def radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem radius_pos (n : ℕ) : 0 < radius n :=
  one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)

theorem radius_tendsto : Tendsto radius atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def bump (n : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨radius n / 2, radius n, half_pos (radius_pos n), half_lt_self (radius_pos n)⟩

def kernel (n : ℕ) : ℝ → ℝ := (bump n).normed volume

theorem kernel_smooth (n : ℕ) : ContDiff ℝ ∞ (kernel n) :=
  (bump n).contDiff_normed

theorem kernel_compact (n : ℕ) : HasCompactSupport (kernel n) :=
  (bump n).hasCompactSupport_normed

theorem kernel_nonneg (n : ℕ) (t : ℝ) : 0 ≤ kernel n t :=
  (bump n).nonneg_normed t

theorem kernel_even (n : ℕ) (t : ℝ) : kernel n (-t) = kernel n t :=
  (bump n).normed_neg t

theorem kernel_mass (n : ℕ) : (∫ t, kernel n t) = 1 :=
  (bump n).integral_normed

theorem kernel_support (n : ℕ) :
    tsupport (kernel n) = Metric.closedBall 0 (radius n) :=
  (bump n).tsupport_normed_eq

theorem kernel_shrinks {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ t ∈ tsupport (kernel n), |t| < δ := by
  filter_upwards [radius_tendsto.eventually (gt_mem_nhds hδ)] with n hn
  intro t ht
  rw [kernel_support, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
  exact ht.trans_lt hn

theorem kernel_integral {F : ℝ → E} (hF : Continuous F) :
    Tendsto (fun n => ∫ t, kernel n t • F t) atTop (𝓝 (F 0)) := by
  have h := ContDiffBump.convolution_tendsto_right_of_continuous
    (μ := volume) (φ := bump) radius_tendsto
    (g := fun u => F (-u)) (hF.comp continuous_id.neg) 0
  simpa only [kernel, convolution_def, zero_sub, neg_neg, neg_zero,
    ContinuousLinearMap.lsmul_apply] using h

def regularize (n : ℕ) : E →L[ℂ] E :=
  op U B (kernel_smooth n).continuous (kernel_compact n)

theorem regularize_bound (n : ℕ) : ‖regularize U B n‖ ≤ ‖B‖ := by
  have h := bound U B (kernel_smooth n).continuous (kernel_compact n)
  simpa only [regularize, abs_of_nonneg (kernel_nonneg n _), kernel_mass, one_mul] using h

theorem regularize_adjoint (n : ℕ) :
    (regularize U B n).adjoint = regularize U B.adjoint n :=
  adjoint U B _ _

theorem regularize_selfAdjoint (hB : IsSelfAdjoint B) (n : ℕ) :
    IsSelfAdjoint (regularize U B n) :=
  selfAdjoint U B hB _ _

theorem regularize_smooth (hx : SmoothVector U x) (n : ℕ) :
    SmoothVector U (regularize U B n x) :=
  smooth U B (kernel_smooth n) (kernel_compact n) hx

theorem strong (x : E) : Tendsto (fun n => regularize U B n x) atTop (𝓝 (B x)) := by
  have h := kernel_integral (F := fun t => U.U (-t) (B (U.U t x))) ((family U B).continuous x)
  simpa only [regularize, op_apply, neg_zero, U.zero, one_apply_eq_self] using h

theorem strong_adjoint (x : E) :
    Tendsto (fun n => (regularize U B n).adjoint x) atTop (𝓝 (B.adjoint x)) := by
  simp_rw [regularize_adjoint]
  exact strong U B.adjoint x

end StressTensor.IsingIII.RealTime.Average
end

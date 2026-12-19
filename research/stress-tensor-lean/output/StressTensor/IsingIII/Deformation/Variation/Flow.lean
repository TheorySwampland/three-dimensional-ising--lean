module

public import StressTensor.IsingIII.Deformation.Variation.Basic
import StressTensor.IsingIII.Deformation.Variation.Path.Trajectory
import StressTensor.IsingIII.Deformation.Variation.Path.Regular
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Smooth local motion for a compact velocity. The trajectories have
one time interval for all initial points. A smooth time cutoff keeps
the global test family inside the interval of joint regularity. -/

@[expose] public section
namespace StressTensor.IsingIII.Deformation.Variation

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Strain (velocity)
open scoped Topology ContDiff

private theorem cutoff {r : ℝ} (hr : 0 < r) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ t, |τ t| < r / 2) ∧
      ∀ t, |t| < r / 4 → τ t = t := by
  let b : ContDiffBump (0 : ℝ) := ⟨r / 4,r / 2,by positivity,by linarith⟩
  refine ⟨fun t => b t * t,b.contDiff.mul contDiff_id,?_,?_⟩
  · intro t
    change |b t * t| < r / 2
    by_cases h : |t| < r / 2
    · rw [abs_mul, abs_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans_lt h
    have hh : b.rOut ≤ dist t 0 := by rw [Real.dist_eq, sub_zero]; exact le_of_not_gt h
    rw [b.zero_of_le_dist hh, zero_mul, abs_zero]
    exact half_pos hr
  intro t ht
  change b t * t = t
  rw [b.one_of_mem_closedBall (Metric.mem_closedBall.mpr (by
    rw [Real.dist_eq, sub_zero]
    exact ht.le)), one_mul]

private theorem compact_velocity {v : Fin 3 → RealTest} (hv : IsCompactFamily v) :
    HasCompactSupport (velocity v) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_iUnion (f := fun i => tsupport ⇑(v i)) fun i => hv i) ?_
  intro x hx
  by_contra hn
  apply hx
  funext i
  change v i x = 0
  exact image_eq_zero_of_notMem_tsupport (fun hi => hn (Set.mem_iUnion.mpr ⟨i,hi⟩))

/-- Construct a smooth motion solving the inverse displacement equation
near zero, with global smooth time dependence and stationary exterior. -/
theorem exists_motion {v : Fin 3 → RealTest} (hv : IsCompactFamily v) :
    Nonempty (Motion v) := by
  let V := -velocity v
  have hV : ContDiff ℝ ∞ V := (show ContDiff ℝ ∞ (velocity v) from
    contDiff_pi.mpr fun i => (v i).smooth _).neg
  have hc : HasCompactSupport V := (compact_velocity hv).neg
  obtain ⟨Φ,hzero,hd,hfixed,hadd⟩ := Path.trajectory V hV hc
  obtain ⟨r,hr,hr₁,hreg⟩ := Path.regular V hV hc Φ hzero hd
  obtain ⟨τ,hτ,hbound,heq⟩ := cutoff hr
  have htime (t : ℝ) : |τ t| < r := (hbound t).trans (half_lt_self hr)
  have hsmall (t : ℝ) : |τ t| + |τ t| < 1 := by linarith only [hbound t,hr₁]
  have hslice (t : ℝ) (ht : |t| < r) : ContDiff ℝ ∞ (Φ t) := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    exact (hreg (t,x) ht).comp x (f := fun y => (t,y))
      (contDiffAt_const.prodMk contDiffAt_id)
  have hinv (t : ℝ) : |-τ t| < r := by rw [abs_neg]; exact htime t
  let φ (t : ℝ) : Point 2 ≃ₜ Point 2 := {
    toFun := Φ (τ t)
    invFun := Φ (-τ t)
    left_inv := fun x => by
      rw [← hadd _ _ (by rw [abs_neg]; exact hsmall t), neg_add_cancel, hzero]
    right_inv := fun x => by
      rw [← hadd _ _ (by rw [abs_neg]; exact hsmall t), add_neg_cancel, hzero]
    continuous_toFun := (hslice _ (htime t)).continuous
    continuous_invFun := (hslice _ (hinv t)).continuous }
  have hτ₀ : τ 0 = 0 := heq 0 (by rw [abs_zero]; positivity)
  refine ⟨⟨φ,r / 8,by positivity,?_,fun t => hslice _ (hinv t),?_,?_,?_,?_⟩⟩
  · refine contDiff_iff_contDiffAt.mpr fun z => ?_
    exact (hreg (τ z.1,z.2) (htime _)).comp z (f := fun y => (τ y.1,y.2))
      ((hτ.contDiffAt.comp z contDiffAt_fst).prodMk contDiffAt_snd)
  · intro x
    change Φ (τ 0) x = x
    rw [hτ₀,hzero]
  · intro x
    have h := hd 0 (by norm_num) x
    rw [hzero] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < r / 4 by positivity)] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    exact congrArg (fun s => Φ s x) (heq t ht)
  · intro t x hx
    exact hfixed _ ((htime t).trans_le hr₁) x (by rw [show V x = -velocity v x from rfl, hx, neg_zero])
  intro t ht
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < r / 8 by positivity)] with s hs x
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  have hts : |t + s| < r / 4 := (abs_add_le t s).trans_lt (by linarith only [ht,hs])
  change Φ (τ (t+s)) x = Φ (τ t) (Φ (τ s) x)
  rw [heq _ hts, heq t (by linarith only [ht,hr]), heq s (by linarith only [hs,hr])]
  exact hadd t s (by linarith only [ht,hs,hr₁]) x

end StressTensor.IsingIII.Deformation.Variation

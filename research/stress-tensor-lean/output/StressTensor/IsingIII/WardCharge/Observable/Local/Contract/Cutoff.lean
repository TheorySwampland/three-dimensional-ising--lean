module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Current.Basic
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Definition.Field
import UniqueCFT.Field.Spectrum.Cone
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith

/-! Compact windows for bounded sets. A single spatial cutoff can be kept
while the time window shrinks through arbitrarily narrow normalized tests. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Contract

open Filter MeasureTheory
open QFTInfra.Foundation (Point)
open QFTInfra.Foundation.Minkowski (Spacelike)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime (doubleCone)
open scoped Topology

variable {C C' : Set (Point 2)} {I : Set ℝ} {h : Current.Time} {η : Current.Space}

/-- The sup norm of a causal displacement is bounded by its time component. -/
theorem causal_norm {v : Point 2} (hv : ¬ Spacelike v) : ‖v‖ ≤ |v 0| := by
  have hs : (∑ j : Fin 2, v j.succ ^ 2) ≤ v 0 ^ 2 := by
    rw [Spacelike, UniqueCFT.GNS.Spectrum.square_eq, not_lt] at hv
    linarith only [hv]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  cases i using Fin.cases with
  | zero => exact le_rfl
  | succ j =>
    exact sq_le_sq.mp ((Finset.single_le_sum (f := fun b : Fin 2 => v b.succ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans hs)

/-- The time band controls the full spatial shadow including its boundary. -/
theorem shadow_bound {x y : Point 2} (hxy : ¬ Spacelike (y - x)) :
    ‖Fin.tail y‖ ≤ |y 0| + ‖x‖ + ‖x‖ := by
  have hx : |x 0| ≤ ‖x‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm _ _
  calc
    ‖Fin.tail y‖ ≤ ‖y‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm y i.succ
    _ ≤ ‖y - x‖ + ‖x‖ := by simpa only [sub_add_cancel] using norm_add_le (y - x) x
    _ ≤ |y 0| + ‖x‖ + ‖x‖ :=
      add_le_add ((causal_norm hxy).trans ((abs_sub (y 0) (x 0)).trans
        (add_le_add le_rfl hx))) le_rfl

theorem bounded_doubleCone (p q : Point 2) : Bornology.IsBounded (doubleCone p q) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨q 0 - p 0 + ‖p‖, fun x hx => ?_⟩
  have hp : 0 < (x - p) 0 := hx.1.1
  have hq : 0 < q 0 - x 0 := hx.2.1
  have hv : ¬ Spacelike (x - p) := not_lt.mpr (le_of_lt hx.1.2)
  calc
    ‖x‖ ≤ ‖x - p‖ + ‖p‖ := by simpa only [sub_add_cancel] using norm_add_le (x - p) p
    _ ≤ |(x - p) 0| + ‖p‖ := add_le_add (causal_norm hv) le_rfl
    _ ≤ q 0 - p 0 + ‖p‖ := by
      rw [abs_of_pos hp, Pi.sub_apply]
      linarith only [hq]

theorem admissible_mono (hs : C' ⊆ C) (hu : Current.Admissible C h η) :
    Current.Admissible C' h η :=
  ⟨hu.time, hu.space, hu.mass, fun x hx => hu.covers x (hs hx)⟩

/-- One spatial test covers the entire causal shadow for a bounded time band. -/
theorem exists_cover (hC : Bornology.IsBounded C) (hI : Bornology.IsBounded I) :
    ∃ η : Current.Space, HasCompactSupport ⇑η ∧
      (⇑η =ᶠ[𝓝 0] fun _ => 1) ∧ Current.Covers C I η := by
  obtain ⟨R,hR,hx⟩ := hC.exists_pos_norm_le
  obtain ⟨T,hT,ht⟩ := hI.exists_pos_norm_le
  let B := T + R + R + 1
  have hb : 0 < B := add_pos (add_pos (add_pos hT hR) hR) zero_lt_one
  let b : ContDiffBump (0 : Fin 2 → ℝ) := ⟨B, B+1, hb, lt_add_one _⟩
  refine ⟨b.hasCompactSupport.toSchwartzMap b.contDiff, b.hasCompactSupport,
    b.eventuallyEq_one_of_mem_ball (Metric.mem_ball_self hb), ?_⟩
  intro x hx' y hy hxy
  apply b.eventuallyEq_one_of_mem_ball
  rw [Metric.mem_ball, dist_zero_right]
  have hs := ht (y 0) hy
  rw [Real.norm_eq_abs] at hs
  exact ((shadow_bound hxy).trans
    (add_le_add (add_le_add hs (hx x hx')) (hx x hx'))).trans_lt (lt_add_one _)

theorem exists_narrow_time {r : ℝ} (hr : 0 < r) :
    ∃ h : Current.Time, HasCompactSupport ⇑h ∧ (∫ t, h t) = 1 ∧
      ∀ t ∈ tsupport ⇑h, |t| < r := by
  let b : ContDiffBump (0 : ℝ) :=
    ⟨r/2/2, r/2, half_pos (half_pos hr), half_lt_self (half_pos hr)⟩
  have hc := b.hasCompactSupport_normed (μ := volume)
  refine ⟨hc.toSchwartzMap b.contDiff_normed, hc, b.integral_normed, ?_⟩
  intro t ht
  change t ∈ tsupport (b.normed volume) at ht
  rw [b.tsupport_normed_eq, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
  exact ht.trans_lt (half_lt_self hr)

/-- The cutoff works for every sufficiently short normalized time test.
In particular it need not vary when taking the equal-time limit. -/
theorem exists_shrinking_window_on (hC : Bornology.IsBounded C) :
    ∃ η : Current.Space, HasCompactSupport ⇑η ∧ (⇑η =ᶠ[𝓝 0] fun _ => 1) ∧
      ∀ r : ℝ, 0 < r → ∃ h : Current.Time, Current.Admissible C h η ∧
        ∀ t ∈ tsupport ⇑h, |t| < r := by
  obtain ⟨η,hη,h₀,hcov⟩ := exists_cover hC
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).isBounded
  refine ⟨η,hη,h₀,fun r hr => ?_⟩
  obtain ⟨h,hh,hm,hsmall⟩ := exists_narrow_time (lt_min hr zero_lt_one)
  refine ⟨h, ⟨hh,hη,hm,?_⟩, fun t ht => (lt_min_iff.mp (hsmall t ht)).1⟩
  intro x hx y hy
  exact hcov x hx y (abs_le.mp (lt_min_iff.mp (hsmall (y 0) hy)).2.le)

theorem exists_shrinking_window :
    ∃ η : Current.Space, HasCompactSupport ⇑η ∧ (⇑η =ᶠ[𝓝 0] fun _ => 1) ∧
      ∀ r : ℝ, 0 < r → ∃ h : Current.Time, Current.Admissible {0} h η ∧
        ∀ t ∈ tsupport ⇑h, |t| < r :=
  exists_shrinking_window_on isCompact_singleton.isBounded

/-- For a prescribed normalized time window, enlarge just the spatial cutoff. -/
theorem exists_space (hC : Bornology.IsBounded C) (hh : HasCompactSupport ⇑h)
    (hm : (∫ t, h t) = 1) : ∃ η, Current.Admissible C h η := by
  obtain ⟨η,hη,_,hc⟩ := exists_cover hC hh.isCompact.isBounded
  exact ⟨η,hh,hη,hm,hc⟩

theorem exists_doubleCone_window (p q : Point 2) :
    ∃ h η, Current.Admissible (doubleCone p q) h η := by
  obtain ⟨h,hh,hm,_⟩ := exists_narrow_time zero_lt_one
  exact ⟨h, exists_space (bounded_doubleCone p q) hh hm⟩

#check @causal_norm
#print axioms causal_norm
#check @shadow_bound
#print axioms shadow_bound
#check @bounded_doubleCone
#print axioms bounded_doubleCone
#check @admissible_mono
#print axioms admissible_mono
#check @exists_cover
#print axioms exists_cover
#check @exists_narrow_time
#print axioms exists_narrow_time
#check @exists_shrinking_window_on
#print axioms exists_shrinking_window_on
#check @exists_shrinking_window
#print axioms exists_shrinking_window
#check @exists_space
#print axioms exists_space
#check @exists_doubleCone_window
#print axioms exists_doubleCone_window

end StressTensor.IsingIII.WardCharge.Observable.Local.Contract
end

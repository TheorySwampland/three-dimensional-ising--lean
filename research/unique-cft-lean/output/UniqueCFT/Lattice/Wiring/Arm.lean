module

public import IsingI.Wall
public import IsingI.WireBound
import IsingI.Bubble
import NonGaussianQFT.Fourier.Energy
import NonGaussianQFT.Mirror.MMS

/-!
# Wired arms on all scales

The uniform square-bubble estimate bounds each layer width by a multiple of
its radius. A fixed shift down the dyadic scales therefore suffices at every
radius. The finite-volume leg comparisons then have no record hypothesis.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Wiring

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI BoxHit WireBound

/-- The sum of layer depths through any dyadic level is at most linear in
the corresponding radius. -/
theorem exists_time_linear (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, wiredTime ν m ≤ C * (2 : ℝ)^m := by
  obtain ⟨_, D, _, hD, h⟩ := square_bubble ν
  have hcost (m : ℕ) : wiredCost ν (2^m) ≤ D * (2 : ℝ)^m := by
    have hr : 0 < (2 : ℕ)^m := by positivity
    have hb : Record.bubble ν (2^m) / Record.mass ν (2^m) ≤ D := by
      rw [div_le_iff₀ (Record.mass_pos ν hr), Record.mass, ← mul_div_assoc]
      exact (h _ hr).2
    rw [wiredCost, mul_comm D]
    simpa using mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (2^m))
  refine ⟨2 * D, by positivity, fun m => ?_⟩
  induction m with
  | zero =>
    simpa [wiredTime] using (hcost 0).trans (by rw [pow_zero]; linarith : D * 2^0 ≤ 2 * D * 2^0)
  | succ m ih =>
    rw [wiredTime_succ]
    refine (add_le_add ih (hcost _)).trans_eq ?_
    rw [pow_succ]
    ring

/-- Uniform depth after rounding, with the same dyadic shift at every level. -/
theorem exists_time_shift (ν : CriticalState) {D : ℝ} (hD : 0 < D) :
    ∃ l : ℕ, ∀ m : ℕ, ⌈D * wiredTime ν m⌉₊ ≤ 2^(m+l) := by
  obtain ⟨C, _, h⟩ := exists_time_linear ν
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt (D * C) (by norm_num : (1 : ℝ) < 2)
  refine ⟨l, fun m => Nat.ceil_le.mpr ?_⟩
  push_cast
  rw [pow_add, mul_comm ((2 : ℝ)^m)]
  refine (mul_le_mul_of_nonneg_left (h m) hD.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hl.le (by positivity)

/-- Uniform plus-boundary one-arm estimate in the axial convention,
including the singleton radius. -/
theorem exists_arm_axial (ν : CriticalState) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℕ, wiredArm r ≤ K * Real.sqrt (axialCorrelation ν r) := by
  obtain ⟨D, hD, htime⟩ := wiredTimeBound ν
  obtain ⟨l, hshift⟩ := exists_time_shift ν hD
  obtain ⟨A, hA, hcomp⟩ := exists_sqrt_axial_shift_bound ν (l+1)
  have hl : 0 < Real.sqrt (axialCorrelation ν (2^l)) :=
    Real.sqrt_pos.mpr (ν.hasEnergyBound.axial_pos ν.selectionMMS _)
  let K := max (1 / Real.sqrt (axialCorrelation ν (2^l))) (12 * A)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K, hK, fun r => ?_⟩
  rcases le_or_gt r (2^l) with hr | hr
  · have h : 1 ≤ K * Real.sqrt (axialCorrelation ν (2^l)) :=
      (div_le_iff₀ hl).mp (le_max_left _ _)
    exact (wiredArm_le_one _).trans (h.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (ν.selectionMMS.antitone hr)) hK.le))
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Nat.le_log_of_pow_le (by decide) hr.le)
  have hlo : 2^(m+l) ≤ r := hm ▸ Nat.pow_log_le_self 2 hr.ne_zero
  have hhi : r ≤ 2^(m+(l+1)) := by
    rw [← add_assoc, ← hm]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) r).le
  calc
    _ ≤ wiredArm ⌈D * wiredTime ν m⌉₊ := wiredArm_antitone ((hshift m).trans hlo)
    _ ≤ 12 * Real.sqrt (axialCorrelation ν (2^m)) := htime m
    _ ≤ 12 * (A * Real.sqrt (axialCorrelation ν (2^(m+(l+1))))) :=
      mul_le_mul_of_nonneg_left (hcomp m) (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul (le_max_right _ _) (Real.sqrt_le_sqrt
        (ν.selectionMMS.antitone hhi)) (Real.sqrt_nonneg _) hK.le

/-- The susceptibility convention has strictly positive density at
each positive radius. -/
theorem exists_arm_density (ν : CriticalState) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℕ, 0 < r → wiredArm r ≤ K * Real.sqrt (density ν r) := by
  obtain ⟨K, hK, harm⟩ := exists_arm_axial ν
  refine ⟨K * Real.sqrt 27, by positivity, fun r hr => ?_⟩
  have hle : axialCorrelation ν r ≤ 27 * density ν r := by
    rw [density, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
    exact ν.selectionMMS.axial_cube_le r hr
  rw [mul_assoc, ← Real.sqrt_mul (by norm_num)]
  exact (harm r).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) hK.le)

/-- Finite-strength comparisons for all sufficiently large radii, with
no restrictions on the domain outside the indicated buffers. -/
theorem exists_leg (ν : CriticalState) :
    ∃ (b R : ℕ) (C : ℝ), 1 ≤ b ∧ 0 < C ∧ ∀ r ≥ R,
      ∀ t : ℝ, 0 ≤ t → SingleLeg ν (mag t) r b C ∧ DoubleLeg ν (wire t) r b C := by
  obtain ⟨K, hK, harm⟩ := exists_arm_density ν
  obtain ⟨b, R, C, hb, hC, hleg⟩ := WireBound.exists_leg ν K hK
  exact ⟨b, max R 1, C, hb, hC, fun r hr =>
    hleg r (max_le_iff.mp hr).1 (harm r (max_le_iff.mp hr).2)⟩

end UniqueCFT.Wiring
end

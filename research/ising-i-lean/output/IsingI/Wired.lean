module

public import IsingI.Wired.Record
import NonGaussianQFT.Fourier.Energy
import NonGaussianQFT.Mirror.MMS
import NonGaussianQFT.Scale.Ratio

/-! Transfer the critical plus-boundary arm estimate to the very radius
where the dyadic power-normalized square bubble attains a record. -/

@[expose] public section
noncomputable section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- The axial comparison controls the loss incurred by moving down a
fixed number of dyadic levels. -/
theorem exists_sqrt_axial_shift_bound (ν : CriticalState) (l : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ m : ℕ, Real.sqrt (axialCorrelation ν (2^m)) ≤
      A * Real.sqrt (axialCorrelation ν (2^(m+l))) := by
  obtain ⟨K, hK, hcomp⟩ := ν.hasEnergyBound.exists_axial_lower_ratio ν.selectionMMS
  refine ⟨Real.sqrt (K * ((2 : ℝ)^l)^2), by positivity, ?_⟩
  intro m
  have hle : 2^m ≤ 2^(m+l) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have he : ((2^(m+l) : ℕ) : ℝ) / ((2^m : ℕ) : ℝ) = (2 : ℝ)^l := by
    push_cast
    rw [pow_add]
    field_simp
  have h := hcomp _ _ (by positivity) hle
  rw [he, div_le_iff₀ (ν.hasEnergyBound.axial_pos ν.selectionMMS _)] at h
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt h

/-- At the shifted radius the accumulated layer width fits inside the
original record. For the finitely many smaller scales, use the unit bound
for the plus magnetization and positivity of the axial two-point function. -/
theorem WiredTimeBound.recordBound {ν : CriticalState} {δ : ℝ}
    (h : WiredTimeBound ν) (hδ : 0 < δ) : WiredRecordBound ν δ := by
  obtain ⟨D, hD, htime⟩ := h
  obtain ⟨l, hshift⟩ := exists_wiredTime_shift ν hδ hD
  obtain ⟨A, hA, hcomp⟩ := exists_sqrt_axial_shift_bound ν l
  have hl : 0 < Real.sqrt (axialCorrelation ν (2^l)) :=
    Real.sqrt_pos.mpr (ν.hasEnergyBound.axial_pos ν.selectionMMS _)
  let K := max (1 / Real.sqrt (axialCorrelation ν (2^l))) (12 * A)
  refine ⟨K, by unfold K; positivity, ?_⟩
  intro r hrec
  obtain ⟨k, rfl⟩ := hrec.dyadic
  rcases le_or_gt k l with hk | hk
  · have hle : 2^k ≤ 2^l := Nat.pow_le_pow_right (by decide) hk
    have hb : 1 ≤ K * Real.sqrt (axialCorrelation ν (2^l)) :=
      (div_le_iff₀ hl).mp (le_max_left _ _)
    exact (wiredArm_le_one _).trans (hb.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (ν.selectionMMS.antitone hle))
        (by unfold K; positivity)))
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk.le
    calc
      _ ≤ wiredArm ⌈D * wiredTime ν m⌉₊ := wiredArm_antitone (hshift m hrec)
      _ ≤ 12 * Real.sqrt (axialCorrelation ν (2^m)) := htime m
      _ ≤ 12 * (A * Real.sqrt (axialCorrelation ν (2^(m+l)))) :=
        mul_le_mul_of_nonneg_left (hcomp m) (by norm_num)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

/-- The layer estimates suffice for every record of any fixed positive
exponent. No information on intervening radii is needed for the arm. -/
theorem WiredLayerBound.recordBound {ν : CriticalState} {δ : ℝ}
    (h : WiredLayerBound ν) (hδ : 0 < δ) : WiredRecordBound ν δ :=
  h.timeBound.recordBound hδ

end IsingI
end

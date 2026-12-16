module

public import IsingI.Wall.Depth

/-! The first-depth argument also proves vanishing of the critical plus
magnetization. Only the crude wall cost is needed for this consequence. -/

@[expose] public section
noncomputable section
namespace IsingI.Wall

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS

open Filter
open scoped Topology

/-- A homogeneous small-field estimate suffices to rule out a jump in
the plus magnetization at the critical point. -/
theorem plus_zero_of_small_field (ν : CriticalState) (h : SmallField ν) :
    plusMagnetizationLimit criticalBeta = 0 := by
  obtain ⟨c, hc, hcap⟩ := h
  obtain ⟨E, _, hslide⟩ := ν.axial_sliding
  let M := plusMagnetizationLimit criticalBeta
  have hM : 0 ≤ M := plusMagnetizationLimit_nonneg criticalBeta_nonneg
  by_contra hne
  have hp : 0 < M := lt_of_le_of_ne hM (Ne.symm hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (144 * (E * axialCorrelation ν 1) / M^2)
  let r := n+1
  have hr : 0 < r := by unfold r; omega
  have hlo : 144 * (E * axialCorrelation ν 1) < (r : ℝ) * M^2 :=
    (div_lt_iff₀ (sq_pos_of_pos hp)).mp (hn.trans_le (Nat.cast_le.mpr n.le_succ))
  obtain ⟨j, _, hj⟩ := exists_level (strength_pos ν hc hr) (level_pos ν r) (hcap r hr)
  have hupper : M ≤ 12 * level ν r :=
    (plusMagnetizationLimit_le_boxExpectation criticalBeta_nonneg j).trans (wiredArm_le hj)
  have hs := pow_le_pow_left₀ hM hupper 2
  rw [mul_pow, level, Real.sq_sqrt (ν.hasEnergyBound.axial_pos ν.selectionMMS r).le] at hs
  have hslide' := hslide 1 (by decide) r hr
  simp only [Nat.cast_one, one_mul] at hslide'
  linarith only [hlo, hslide', mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) r)]

/-- The full decreasing sequence of critical plus-box arm values
converges to zero. -/
theorem tendsto_zero_of_small_field (ν : CriticalState) (h : SmallField ν) :
    Tendsto wiredArm atTop (𝓝 0) := by
  have ht := tendsto_boxExpectation_plus_origin criticalBeta_nonneg
  rw [plus_zero_of_small_field ν h] at ht
  exact (tendsto_add_atTop_iff_nat 1).mp ht

end IsingI.Wall
end

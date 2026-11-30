module

public import NonzeroQFT.SelectionInfrared
public import NonzeroQFT.SelectionContact
public import NonzeroQFT.SelectionSusceptibility

/-! A bound on the future squared susceptibility ratio at selected scales suffices
for the far-distance estimate in the fixed probe's units. -/

@[expose] public section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter

/-- An upper bound on all later squared susceptibility ratios relative to the selected radius. -/
def FutureSusceptibilitySquaredRatio (ν : CriticalState) (N : ℕ → ℕ) : Prop :=
  ∀ j r : ℕ, N j ≤ r →
    boxSusceptibility ν r / (r : ℝ) ^ 2 ≤
      2 * (boxSusceptibility ν (N j) / (N j : ℝ) ^ 2)

/-- In the probe's units, the box comparison and the selected future ratio give
inverse-distance decay beyond physical distance one. -/
theorem FutureSusceptibilitySquaredRatio.selectedPointwiseDecay
    {ν : CriticalState} {N : ℕ → ℕ} (hfuture : FutureSusceptibilitySquaredRatio ν N)
    (hN : Tendsto N atTop atTop) : SelectedPointwiseDecay ν N := by
  obtain ⟨A, hA, havg⟩ := ν.boxAverageBound
  obtain ⟨C, hC, hvar⟩ := ν.exists_susceptibility_le_normalization_sq 1
  let D := A * 2 * C
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℕ))] with j hj
  intro z hz
  let n : ℝ := N j
  let r : ℝ := latticeRadius z
  let a := n⁻¹
  let Z := normalization ν selectionProbe a
  have hn : 0 < n := Nat.cast_pos.mpr hj
  have hr_nat : 0 < latticeRadius z := hj.trans_le hz
  have hr : 0 < r := Nat.cast_pos.mpr hr_nat
  have hZ : 0 < Z := (ν.selectionProbe_variance (N j) hj (isMagnetizationAtMesh (inv_pos.mpr hn))).1
  have hχ : a ^ 3 * boxSusceptibility ν (N j) ≤ C * Z ^ 2 := by
    simpa only [one_mul] using hvar (N j) hj
  have hχn : boxSusceptibility ν (N j) / n ^ 2 ≤ C * Z ^ 2 * n := by
    calc
      _ = (a ^ 3 * boxSusceptibility ν (N j)) * n := by
        dsimp only [a]
        field_simp [hn.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hχ hn.le
  have hpoint : spinCorrelation ν z ≤ D * Z ^ 2 / (r / n) := by
    calc
      _ ≤ A * boxSusceptibility ν (latticeRadius z) / r ^ 3 := havg z hr_nat
      _ = A * (boxSusceptibility ν (latticeRadius z) / r ^ 2) / r := by
        field_simp [hr.ne']
      _ ≤ A * (2 * (boxSusceptibility ν (N j) / n ^ 2)) / r :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hfuture j _ hz) hA.le) hr.le
      _ ≤ A * (2 * (C * Z ^ 2 * n)) / r :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hχn (by norm_num)) hA.le) hr.le
      _ = _ := by dsimp only [D]; field_simp [hn.ne', hr.ne']
  change (Z⁻¹ * a ^ 3) ^ 2 * spinCorrelation ν z ≤ D * a ^ 6 / (r / n)
  calc
    _ ≤ (Z⁻¹ * a ^ 3) ^ 2 * (D * Z ^ 2 / (r / n)) :=
      mul_le_mul_of_nonneg_left hpoint (sq_nonneg _)
    _ = _ := by field_simp [hZ.ne', hr.ne', hn.ne']

end ConstructiveQFT.Model.Ising3D.ScalingLimit

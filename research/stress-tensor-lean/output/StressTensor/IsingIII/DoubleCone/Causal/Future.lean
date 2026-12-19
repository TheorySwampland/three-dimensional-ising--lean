module

public import StressTensor.IsingIII.DoubleCone.Causal.Isometry

/-! A sum of squares keeps the time component future-directed in the
whole positive-denominator domain, including null directions. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open Matrix QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

open QFTInfra.Foundation.Minkowski

variable {z : Point 2}

/-- Multiplying the new time coordinate by the old time and the
denominator gives two squares and the causal mass term. -/
theorem L_time_identity (hz : 0 < d z) (v : Point 2) :
    d z * v 0 * ((L z).mulVec v) 0 =
      ((z 1 - 1) * v 0 - z 0 * v 1) ^ 2 + (z 2 * v 0 - z 0 * v 2) ^ 2 -
      z 0 ^ 2 * square v := by
  rw [L_reflection, square_coordinates]
  change d z * v 0 * (v 0 - reflectionFactor z v * z 0) = _
  rw [reflectionFactor]
  field_simp
  unfold d
  ring

private theorem zero_time {v : Point 2} (hs : square v ≤ 0) (ht : v 0 = 0) : v = 0 := by
  rw [square_coordinates, ht] at hs
  have h₁ : v 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 2)])
  have h₂ : v 2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 1)])
  funext i
  fin_cases i
  · exact ht
  · exact h₁
  · exact h₂

theorem L_closed_future (hz : 0 < d z) {v : Point 2} (hv : v ∈ closedFutureCone 2) :
    (L z).mulVec v ∈ closedFutureCone 2 := by
  refine ⟨?_, (L_square hz v).trans_le hv.2⟩
  rcases hv.1.eq_or_lt with ht | ht
  · rw [zero_time hv.2 ht.symm, mulVec_zero]
    exact le_rfl
  apply nonneg_of_mul_nonneg_right _ (mul_pos hz ht)
  rw [L_time_identity hz]
  exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hv.2).trans
    (add_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem LInv_closed_future (hz : 0 < dInv z) {v : Point 2} (hv : v ∈ closedFutureCone 2) :
    (LInv z).mulVec v ∈ closedFutureCone 2 := by
  have hp : 0 < d (rho z) := by simpa [d, dInv, rho] using hz
  have hr : rho v ∈ closedFutureCone 2 := ⟨hv.1, (square_rho v).trans_le hv.2⟩
  rw [LInv_reflection]
  have he := L_closed_future hp hr
  exact ⟨he.1, (square_rho _).trans_le he.2⟩

private theorem open_of_timelike {v : Point 2} (hv : v ∈ closedFutureCone 2) (hs : square v < 0) :
    v ∈ openFutureCone 2 := by
  refine ⟨lt_of_le_of_ne hv.1 fun ht => ?_, hs⟩
  rw [zero_time hs.le ht.symm, square_coordinates] at hs
  norm_num at hs

theorem L_future (hz : 0 < d z) {v : Point 2} (hv : v ∈ openFutureCone 2) :
    (L z).mulVec v ∈ openFutureCone 2 :=
  open_of_timelike (L_closed_future hz ⟨hv.1.le, hv.2.le⟩) ((L_square hz v).trans_lt hv.2)

theorem LInv_future (hz : 0 < dInv z) {v : Point 2} (hv : v ∈ openFutureCone 2) :
    (LInv z).mulVec v ∈ openFutureCone 2 :=
  open_of_timelike (LInv_closed_future hz ⟨hv.1.le, hv.2.le⟩) ((LInv_square hz v).trans_lt hv.2)

theorem square_scale (r : ℝ) (v : Point 2) : square (r • v) = r ^ 2 * square v := by
  simp only [square_coordinates, Pi.smul_apply, smul_eq_mul]
  ring

private theorem smul_future {r : ℝ} (hr : 0 < r) {v : Point 2} (hv : v ∈ openFutureCone 2) :
    r • v ∈ openFutureCone 2 :=
  ⟨mul_pos hr hv.1, (square_scale _ _).trans_lt (mul_neg_of_pos_of_neg (sq_pos_of_pos hr) hv.2)⟩

theorem scale_L_future (hz : 0 < d z) {v : Point 2} (hv : v ∈ openFutureCone 2) :
    scale z • ((L z).mulVec v) ∈ openFutureCone 2 :=
  smul_future (div_pos zero_lt_two hz) (L_future hz hv)

theorem invScale_LInv_future (hz : 0 < dInv z) {v : Point 2} (hv : v ∈ openFutureCone 2) :
    invScale z • ((LInv z).mulVec v) ∈ openFutureCone 2 :=
  smul_future (div_pos zero_lt_two hz) (LInv_future hz hv)

theorem time_future : (![1, 0, 0] : Point 2) ∈ openFutureCone 2 := by
  norm_num [openFutureCone, square_coordinates]

theorem L_time_future (hz : 0 < d z) :
    (L z).mulVec ![1, 0, 0] ∈ openFutureCone 2 := L_future hz time_future

theorem LInv_time_future (hz : 0 < dInv z) :
    (LInv z).mulVec ![1, 0, 0] ∈ openFutureCone 2 := LInv_future hz time_future

theorem scale_L_time_future (hz : 0 < d z) :
    scale z • ((L z).mulVec ![1, 0, 0]) ∈ openFutureCone 2 := scale_L_future hz time_future

theorem invScale_LInv_time_future (hz : 0 < dInv z) :
    invScale z • ((LInv z).mulVec ![1, 0, 0]) ∈ openFutureCone 2 :=
  invScale_LInv_future hz time_future

end StressTensor.IsingIII.DoubleCone
end

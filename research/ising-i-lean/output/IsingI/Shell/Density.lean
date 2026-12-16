module

public import IsingI.BoxHit.Definition
import NonGaussianQFT.Sliding.Actual

/-! The sliding infrared estimate in the units of a shell average. -/

@[expose] public section
noncomputable section
namespace IsingI.Shell

open ConstructiveQFT.Model.Ising3D.ScalingLimit BoxHit

theorem density_ratio (ν : CriticalState) :
    ∃ A : ℝ, 0 < A ∧ ∀ s r : ℕ, 0 < s → s ≤ r →
      density ν r ≤ A * ((s : ℝ) / r) * density ν s := by
  obtain ⟨A, hA, h⟩ := ν.selectionSlidingInfrared
  refine ⟨A, hA, fun s r hs hsr => ?_⟩
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr (hs.trans_le hsr)
  have hh := h r s hs hsr
  unfold density
  field_simp at hh ⊢
  linarith only [hh]

/-- One fixed dilation, chosen before the number of shells, halves the
square root of the density at each step. -/
theorem exists_dilation (ν : CriticalState) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ r : ℕ, 0 < r →
      2 * Real.sqrt (density ν (16 * (d * r))) ≤ Real.sqrt (density ν r) := by
  obtain ⟨A, hA, h⟩ := density_ratio ν
  obtain ⟨d, hd⟩ := exists_nat_gt (4*A)
  have hd' : 0 < (d : ℝ) := lt_trans (by positivity) hd
  have hd₀ : 0 < d := Nat.cast_pos.mp hd'
  refine ⟨d, hd₀, fun r hr => ?_⟩
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hmul : r ≤ 16 * (d * r) := by
    have := Nat.le_mul_of_pos_left r hd₀
    omega
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [mul_pow, Real.sq_sqrt (density_pos ν (hr.trans_le hmul)).le,
    Real.sq_sqrt (density_pos ν hr).le]
  calc
    _ ≤ 2^2 * (A * ((r : ℝ) / ↑(16*(d*r))) * density ν r) :=
      mul_le_mul_of_nonneg_left (h r _ hr hmul) (by norm_num)
    _ = (4*A / (16*d)) * density ν r := by push_cast; field_simp; ring
    _ ≤ _ := mul_le_of_le_one_left (density_pos ν hr).le
      ((div_le_one (by positivity)).mpr (by linarith only [hd, hd']))

end IsingI.Shell
end

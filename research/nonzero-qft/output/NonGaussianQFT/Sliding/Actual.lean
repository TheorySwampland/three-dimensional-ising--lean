module

public import NonGaussianQFT.Sliding.Shell
public import NonGaussianQFT.Mirror.MMS
import NonGaussianQFT.Sliding.Square
import NonGaussianQFT.Sliding.Sum

/-! Sliding infrared control for the critical free state.

Write `q(n)` for the axial two-point function. Comparing two parallel squares
bounds `t (q(4t) - q(8t))` by the summed normal drop in the plane at height
`8k`. The near part costs a constant times `k q(k)`. The far part can be made
arbitrarily small relative to the finite supremum of `n q(n)` for `n ≥ k`.
Absorbing it yields a bound uniform in both radii.
-/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Sliding

/-- The product of axial distance and two-point function is decreasing
up to a fixed multiplicative constant on all positive integer scales. -/
theorem CriticalState.axial_sliding (ν : CriticalState) :
    ∃ E : ℝ, 0 < E ∧ ∀ k : ℕ, 0 < k → ∀ n : ℕ, k ≤ n →
      (n : ℝ) * axialCorrelation ν n ≤ E * ((k : ℝ) * axialCorrelation ν k) := by
  have m := ν.selectionMMS
  obtain ⟨D, hD, hsum⟩ := plane_sum (10 * 64^3) (by norm_num)
  obtain ⟨E, hE, h⟩ := absorb D hD
  refine ⟨E, hE, fun k hk => h _ m.antitone (fun n => ν.spinCorrelation_nonneg _)
    (axial_bounded m) k hk ?_⟩
  intro M hM hm t ht
  have hq : 0 ≤ axialCorrelation ν k := ν.spinCorrelation_nonneg _
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hB := mul_nonneg hk'.le hq
  apply axial_change m (by omega : 0 < 4*k) ht (by positivity)
  refine hsum k hk _ M hB hM _ ?_ (slice_far m hk hM hm)
  intro z
  apply (le_div_iff₀ (pow_pos hk' 2)).mpr
  linarith only [mul_le_mul_of_nonneg_left (slice_near m hk z) hk'.le, hB]

/-- The susceptibility divided by the squared box radius is decreasing up to
a uniform multiplicative constant for the critical free Ising state. -/
theorem CriticalState.selectionSlidingInfrared (ν : CriticalState) :
    SelectionSlidingInfrared ν :=
  Sliding.of_axial ν.selectionMMS ν.axial_sliding

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end

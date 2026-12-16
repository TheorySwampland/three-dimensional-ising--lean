module

public import IsingI.Wired.Basic
public import IsingI.BoxHit.Definition
import NonGaussianQFT.Mirror.MMS

/-! The same plus-arm estimate in units of the mean box correlation. -/

@[expose] public section
noncomputable section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit

theorem WiredRecordBound.densityBound {ν : CriticalState} {δ : ℝ}
    (h : WiredRecordBound ν δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℕ, IsBubbleRecord ν δ r →
      wiredArm r ≤ K * Real.sqrt (BoxHit.density ν r) := by
  obtain ⟨K, hK, hk⟩ := h
  refine ⟨K * Real.sqrt 27, by positivity, ?_⟩
  intro r hrec
  have hr := hrec.pos
  have hle : axialCorrelation ν r ≤ 27 * BoxHit.density ν r := by
    rw [BoxHit.density, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
    exact ν.selectionMMS.axial_cube_le r hr
  rw [mul_assoc, ← Real.sqrt_mul (by norm_num)]
  exact (hk r hrec).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) hK.le)

end IsingI
end

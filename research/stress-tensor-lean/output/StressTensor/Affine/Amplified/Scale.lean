module

public import QFTModel.Ising3D.Definition
public import UniqueCFT.Lattice.Observation.SignalGridScale

/-! Per-level form of the volume cost, including a stopping scale strictly
below the largest dyadic block. The exponent and coefficient do not
depend on the observation radius or on the window enlargement factor. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Amplified

open QFTModel.Ising3D UniqueCFT.Overlap UniqueCFT.Observation
open UniqueCFT.Observation.Signal (dyadicWidth)

theorem exists_grid_cost (ν : CriticalState) {C d : ℝ} (hC : 0 < C) (hd : 0 < d) :
    ∃ γ A : ℝ, γ < 3 / 4 ∧ 0 < A ∧ ∀ (s : ℝ) (m : ℕ), (2 : ℝ) ^ m ≤ s →
      s < (2 : ℝ) ^ (m + 1) → ∀ k ≤ m, ∀ M : ℝ, 1 ≤ M →
        M ^ 3 * s ^ 3 * (d / varianceScale ν s) * Gibbs.gridEnvelope ν C k ^ 2 ≤
          M ^ 3 * A * dyadicWidth (m + 1) k ^ (-(2 * γ)) := by
  obtain ⟨γ, A, hγ, hA, h⟩ := Gibbs.exists_grid_cost ν hC (D := 1) zero_lt_one hd
  refine ⟨γ, A, hγ, hA, ?_⟩
  intro s m hs hs' k hk M hM
  simpa only [one_mul, mul_assoc] using mul_le_mul_of_nonneg_left
    (h s m hs hs' k hk) (show 0 ≤ M ^ 3 by positivity)

end StressTensor.Affine.Amplified
end

module

public import UniqueCFT.Model.ExponentBounds
import UniqueCFT.Lattice.BubbleFinal

/-! Strict bounds for every spin exponent of the actual critical lattice.
The only scaling hypothesis concerns ratios of a single variance probe. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

/-- One compact interval inside the strict range works for all probes. -/
theorem uniform_spin_exponent_bounds (ν : CriticalState) :
    ∃ α γ : ℝ, 1 / 2 < α ∧ α < γ ∧ γ < 3 / 4 ∧
      ∀ (p : NormalizationTest) (Δ : ℝ), HasScalingExponent ν p Δ → α ≤ Δ ∧ Δ ≤ γ :=
  uniform_spin_exponent_bounds_of_sliding ν (TwoPoint.root_sliding_power ν)

/-- A scaling exponent for any variance probe lies strictly between the
free-field and square-bubble thresholds. -/
theorem spin_exponent_bounds (ν : CriticalState) (p : NormalizationTest)
    (Δ : ℝ) (hΔ : HasScalingExponent ν p Δ) : 1 / 2 < Δ ∧ Δ < 3 / 4 :=
  spin_exponent_bounds_of_sliding ν p Δ hΔ (TwoPoint.root_sliding_power ν)

/-- Strict positivity of the anomalous dimension in three dimensions. -/
theorem spin_exponent_above_free (ν : CriticalState) (p : NormalizationTest)
    (Δ : ℝ) (hΔ : HasScalingExponent ν p Δ) : 1 / 2 < Δ :=
  (spin_exponent_bounds ν p Δ hΔ).1

/-- The magnetic scaling dimension is strictly below three quarters. -/
theorem spin_exponent_below_three_quarters (ν : CriticalState) (p : NormalizationTest)
    (Δ : ℝ) (hΔ : HasScalingExponent ν p Δ) : Δ < 3 / 4 :=
  (spin_exponent_bounds ν p Δ hΔ).2

end UniqueCFT
end

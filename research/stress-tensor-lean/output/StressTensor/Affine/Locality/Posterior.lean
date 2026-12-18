module

public import StressTensor.Affine.Locality.Ratio
public import StressTensor.Local.Screen.Expect

/-! Comparing normalized posterior readings in either direction across
a band. A change in amplitudes and the report itself may be simultaneous. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality

open MeasureTheory QFTModel.Ising3D UniqueCFT.Mixing
open StressTensor.Local.Screen

variable {ν : CriticalState} {D I T : Finset Site} {b c : Site → ℝ} {y z : Space D}
    {e : Space D → ℝ}

/-- Pointwise perturbation bound for all positive readings on I. -/
def Relative (ν : CriticalState) (I : Finset Site) (b c : Site → ℝ)
    (y z : Space D) (d : ℝ) : Prop :=
  ∀ F : SpinConfiguration → ℝ, SpinLocal I F → (∀ σ, 0 ≤ F σ) →
    |expect ν D c z F - expect ν D b y F| ≤ d * expect ν D b y F

theorem relative_of_band
    (h : RelativeBound ν D b I T e ∨ RelativeBound ν D b T I e)
    (hT : DiffersOn T b c y z) : Relative ν I b c y z (e y) := by
  intro F hF hpos
  have hr (σ : SpinConfiguration) : 0 ≤ likelihood D c z σ / likelihood D b y σ :=
    div_nonneg (likelihood_pos σ).le (likelihood_pos σ).le
  refine expect_sub_abs (integral_likelihood_pos ν D b y) (integral_likelihood_pos ν D c z) ?_
  rcases h with h | h
  · have hs := h y _ _ hF hT.ratio_local hpos
    simpa only [abs_of_nonneg (hr _), mul_assoc (F _), ratio_weight] using hs
  · have hs := h y _ _ hT.ratio_local hF hr
    have he (σ : SpinConfiguration) :
        (likelihood D c z σ / likelihood D b y σ * F σ) * likelihood D b y σ =
        F σ * likelihood D c z σ := by
      rw [mul_comm _ (F σ), mul_assoc, ratio_weight]
    simp only [he, ratio_weight, abs_of_nonneg (hpos _)] at hs
    rw [mul_comm (∫ σ, likelihood D c z σ ∂ν.val.toMeasure), mul_right_comm (e y)] at hs
    exact hs

end StressTensor.Affine.Locality
end

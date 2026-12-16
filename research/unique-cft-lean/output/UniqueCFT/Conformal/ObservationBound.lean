module

public import UniqueCFT.Analysis.ObservationScaleBound
public import UniqueCFT.Conformal.VariationTest

/-! From the observation bound to the vanishing variation of the
characteristic functional. The common Gaussian factor can be removed
after taking the microscopic limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter QFTInfra.Foundation QFTModel.Ising3D
open scoped Topology

/-- The gain common to boundary cells and cells at the test singularity. -/
def observationGain (Δ : ℝ) : ℝ := min (2 * Δ - 1) (1 - Δ)

/-- The factor from the independent centered Gaussian noise, with V the
squared norm of the test. Only its independence of h is required. -/
def observationAttenuation (Δ V N : ℝ) : ℝ :=
  Real.exp (-(N ^ (2 * Δ - 3) * V) / 2)

variable {Δ : ℝ} {μ : FieldLaw}

theorem observationGain_pos (hlo : 1/2 < Δ) (hhi : Δ < 1) : 0 < observationGain Δ :=
  lt_min (by linarith) (by linarith)

theorem observationAttenuation_one (hΔ : Δ < 3/2) (V : ℝ) :
    Tendsto (observationAttenuation Δ V) atTop (𝓝 1) := by
  have hp : Tendsto (fun N : ℝ => N ^ (2 * Δ - 3)) atTop (𝓝 0) := by
    simpa only [neg_neg] using
      tendsto_rpow_neg_atTop (show 0 < -(2 * Δ - 3) by linarith)
  unfold observationAttenuation
  simpa only [Function.comp_def, zero_mul, neg_zero, zero_div, Real.exp_zero]
    using Real.continuous_exp.continuousAt.tendsto.comp ((hp.mul_const V).neg.div_const 2)

/-- A common weight tending to one costs at most a fixed factor in the
eventual bound. No convergence rate for the weight is required. -/
theorem ObservationBound.of_attenuated {q η : ℝ} {F w : ℝ → ℝ}
    (hw : Tendsto w atTop (𝓝 1))
    (hb : ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∀ j : ℕ, 0 < j →
      ∀ N M L h : ℕ → ℝ, ObservationRegime N M L h →
        ∃ C : ℝ, ∀ᶠ k in atTop,
          |w (N k) * F (h k)| ≤ C * observationError q η δ j (N k) (M k) (L k) (h k)) :
    ObservationBound q η F := by
  refine ⟨1, zero_lt_one, fun δ hδ hδ' _ => ⟨0, ?_⟩⟩
  intro j hj N M L h r
  obtain ⟨C, hC⟩ := hb δ hδ hδ' j hj N M L h r
  refine ⟨2 * C, ?_⟩
  filter_upwards [hC, (hw.comp r.largeN).eventually_const_le (show (1/2 : ℝ) < 1 by norm_num)]
    with k hk hlow
  change 1 / 2 ≤ w (N k) at hlow
  rw [abs_mul, abs_of_pos (show 0 < w (N k) by linarith)] at hk
  linarith only [hk, mul_le_mul_of_nonneg_right hlow (abs_nonneg (F (h k)))]

/-- The observation estimate for each compactly supported test. The chosen
constants and eventually valid ranges may depend on the test. -/
def CosineObservationBound (Δ : ℝ) (μ : FieldLaw) : Prop :=
  ∀ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) →
    ObservationBound (2 * Δ) (observationGain Δ) (cosineVariation Δ μ f)

/-- A single vanishing sequence per test suffices for differentiation. -/
theorem CosineObservationBound.vanishing (hb : CosineObservationBound Δ μ)
    (hlo : 1/2 < Δ) (hhi : Δ < 1) : VanishingCosineVariation Δ μ :=
  fun f hf => (hb f hf).vanishing (by linarith) (observationGain_pos hlo hhi)

end UniqueCFT
end

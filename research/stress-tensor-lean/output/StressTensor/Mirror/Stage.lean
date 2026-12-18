module

public import StressTensor.Mirror.Profile
public import StressTensor.Mirror.Propagation
public import StressTensor.Kernel.Main

/-!
# Entry points for the fixed-template projection

These implications concern actual conditional predictors in the
critical model. The finite-dimensional question is simplicity and
nonvanishing of the shear mode at level three. An initial growth
estimate for the chosen microscopic stencil is needed separately.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Mixing
open UniqueCFT.Radial (Space)
open Shear (CubeLine Direction Simple cubeProfile)

variable {ν : CriticalState} {p : NormalizationTest} {b : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {k : Frame} {B κ δ : ℝ} {U : Finset Site} {Z : SpinConfiguration → ℝ}
    {hμ : IsSubsequentialScalingLimit ν p b μ} {x : Space μ}

theorem calibrated_parameters (hcf : IsConformalField μ Δ)
    (hsim : Simple hμ hcf.1) (hx : Direction hμ hcf.1 x) (hn : ‖x‖ = 1) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ k : Frame, ProfileLine (LocalCharacter hμ k) δ (cubeProfile hμ hcf.1 k.normal x)) ∧
      ∀ κ : ℝ, 0 < κ → κ < 1/32 → ∀ᶠ B : ℝ in atTop, Admissible B κ δ := by
  obtain ⟨d, hd, h⟩ := profile_both hcf hsim hx hn
  exact ⟨d, hd, h, fun _ hk hk' => admissible_eventually hk hk' hd⟩

variable (hf : IsFullScalingLimit ν p μ) (hs : IsScaleCovariant μ Δ)
    (hl : CubeLine (LocalCharacter hμ k) δ) (hpar : Admissible B κ δ)

include hf hs hl hpar

theorem block_line :
    CompactLine ν k B (Lp ℝ 2 μ.toMeasure) (leading B) (remainder B δ) :=
  compact_line hμ hf (fun r => Kernel.cubic r hs) hl hpar.large

theorem block_gain :
    ∀ᶠ t : ℝ in atTop, ∀ (S : Finset Site) (F : SpinConfiguration → ℝ) (hF : SpinLocal S F),
      Character k F → Inside t S →
      threshold B κ * ‖forecast ν hF t‖ ≤ ‖forecast ν hF (B*t)‖ →
      2 * threshold B κ * ‖forecast ν hF (B*t)‖ ≤ ‖forecast ν hF (B*(B*t))‖ :=
  uniform_propagation hμ hf (fun r => Kernel.cubic r hs) hl hpar

theorem retained (hZ : SpinLocal U Z) (hZk : Character k Z)
    (hg : Growth (fun t => ‖forecast ν hZ t‖) B (threshold B κ)) :
    ∀ᶠ t : ℝ in atTop, 0 < ‖forecast ν hZ t‖ ∧
      threshold B κ * ‖forecast ν hZ t‖ ≤ ‖forecast ν hZ (B*t)‖ :=
  retention hμ hf (fun r => Kernel.cubic r hs) hl hpar hZ hZk hg

/-- Estimate (2) of the fixed-unit argument. Both constants depend
only on the block parameters, not on the inner radius or the readings. -/
theorem projection (hZ : SpinLocal U Z) (hZk : Character k Z)
    (hg : Growth (fun t => ‖forecast ν hZ t‖) B (threshold B κ)) :
    ∀ᶠ r : ℝ in atTop, ∀ (S : Finset Site) (A : SpinConfiguration → ℝ) (hA : SpinLocal S A),
      Character k A → Inside r S →
      ∃ c : ℝ, |c| ≤ tailFactor (threshold B κ) (blockRate B (3+δ/2)) *
          ‖reading ν hA‖ / ‖forecast ν hZ r‖ ∧
        ∀ t : ℝ, r ≤ t → ‖forecast ν hA t - c • forecast ν hZ t‖ ≤
          powerFactor B (threshold B κ) (3+δ/2) * (r / t) ^ (3+δ/2) * ‖reading ν hA‖ := by
  have he := remainder_nonneg (zero_lt_one.trans hpar.one_lt) δ
  have ha : remainder B δ < threshold B κ := by linarith only [hpar.error, he]
  have hp : 0 ≤ 3 + δ/2 := by linarith only [hpar.gain]
  have h := projection_of_compact (block_line hf hs hl hpar) hpar.one_lt hp he ha hpar.fit
    hpar.gap hZ hZk (retained hf hs hl hpar hZ hZk hg)
  exact (h.and (inside_eventually U)).mono fun _ hr => hr.1 hr.2

end StressTensor.Mirror
end

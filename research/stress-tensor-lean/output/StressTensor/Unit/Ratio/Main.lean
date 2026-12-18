module

public import StressTensor.Unit.Ratio.Limit
public import StressTensor.Unit.ShellBound
public import StressTensor.Contact.Coarse

/-! Two-scale matching of a polarized affine cell and the original
one-ring lattice template at a fixed positive physical radius. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit.Ratio

open Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Contact StressTensor.Mirror
open scoped Topology

/-- Unscaled shell comparison in the raw channel normalization. -/
def ChannelEstimate (ν : CriticalState) (ℓ : ℝ × ℝ) (j : Channel)
    (ω δ τ : ℝ) (N : ℕ) : Prop :=
  Estimate (fun h R => (coarseSide h R : ℝ))
    (fun h R t => ‖(coarse ν ω h j.polarization).exterior ν R t -
      (-1 / j.amount ℓ) • forecast ν j.support t‖) ω δ τ N

variable {ν : CriticalState} {ℓ : ℝ × ℝ} {j : Channel} {ω δ τ : ℝ} {N : ℕ}

theorem scaled_channel (hω : 0 < ω) (hδ : 0 < δ) (hτ : 0 < τ) (hN : 3 < N)
    (hgap : 0 < δ - ω * (3 + δ)) (h : ChannelEstimate ν ℓ j ω δ τ N)
    {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun x : ℝ × ℝ => x.2^3 *
      ‖(coarse ν ω x.1 j.polarization).exterior ν x.2 (ρ * x.2) -
        forecast ν ((template_cubic ℓ).local_contract j.polarization) (ρ * x.2)‖)
      ((𝓝[>] 0).curry atTop) (𝓝 0) := by
  simp only [Channel.forecast_template]
  exact Estimate.scaled h odd_width (fun _ _ _ => norm_nonneg _) hω hδ hτ hN hgap hρ

theorem channel (hω : 0 < ω) (hδ : 0 < δ) (hτ : 0 < τ) (hN : 3 < N)
    (hgap : 0 < δ - ω * (3 + δ)) (h : ChannelEstimate ν ℓ j ω δ τ N) :
    ∀ (ρ ε : ℝ), 0 < ρ → 0 < ε → ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      R^3 * ‖(coarse ν ω h j.polarization).exterior ν R (ρ * R) -
        forecast ν ((template_cubic ℓ).local_contract j.polarization) (ρ * R)‖ ≤ ε :=
  fun _ _ hρ hε => (scaled_channel hω hδ hτ hN hgap h hρ).eventually_le_const hε

theorem mesh_channel (hω : 0 < ω) (hδ : 0 < δ) (hτ : 0 < τ) (hN : 3 < N)
    (hgap : 0 < δ - ω * (3 + δ)) (h : ChannelEstimate ν ℓ j ω δ τ N)
    {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun x : ℝ × ℝ => x.2⁻¹^3 *
      ‖(coarse ν ω x.1 j.polarization).exterior ν x.2⁻¹ (ρ * x.2⁻¹) -
        forecast ν ((template_cubic ℓ).local_contract j.polarization) (ρ * x.2⁻¹)‖)
      ((𝓝[>] 0).curry (𝓝[>] 0)) (𝓝 0) :=
  (scaled_channel hω hδ hτ hN hgap h hρ).comp invert

end StressTensor.Unit.Ratio
end

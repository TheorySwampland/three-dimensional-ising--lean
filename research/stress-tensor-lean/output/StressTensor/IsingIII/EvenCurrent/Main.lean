module

public import StressTensor.IsingIII.EvenCurrent.Zero
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Spin

/-! Higher-spin primary currents on an actual magnetic sphere.
The odd exclusion fixes the spin-reversal character of a saturated
primary. The even exclusion then removes every spin at least three. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open UniqueCFT.Radial QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RadialSpin.Odd
open scoped RealInnerProductSpace
open StressTensor.IsingIII.RadialSpin

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)

local notation "limitLaw" => IsFullScalingLimit.isSubsequentialScalingLimit (Probe.full h p) ha
local notation "scaleLaw" => Probe.scale h p

/-- A symmetric traceless primary tensor with spin ℓ ≥ 3 and energy
ℓ + 1 is zero. No reflection law or spin-reversal character is assumed. -/
theorem primary_zero (ℓ : ℕ) (hℓ : 3 ≤ ℓ)
    (J : Rank.Index ℓ → Space (Probe.law η p))
    (hs : Rank.Symmetric J) (ht : Rank.Tracefree J) (hc : Rank.Covariant limitLaw J)
    (hp : ∀ v, UniqueCFT.Radial.Primary limitLaw scaleLaw ((ℓ:ℝ)+1) (J v)) :
    J = 0 :=
  even_primary_zero h p ha ℓ hℓ J hs ht hc
    (Intrinsic.primary_even h p ha ℓ (by omega) J hs ht hc hp) hp

end StressTensor.IsingIII.EvenCurrent
end

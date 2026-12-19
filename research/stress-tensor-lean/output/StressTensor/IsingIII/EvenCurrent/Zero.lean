module

public import StressTensor.IsingIII.EvenCurrent.Global
public import StressTensor.IsingIII.EvenCurrent.Special
import StressTensor.IsingIII.RadialSpin.Odd.Rank.Visibility
import StressTensor.Shear.Matrix.Vacuum
import Mathlib.Tactic.Ring

/-! Vanishing of higher primary currents on the actual radial sphere.
The same magnetic point and the same cutoff test the constant and
skew-linear charges of every two-index slice. -/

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

/-- The constant-charge argument controls the entire lowest magnetic
level, so this intermediate criterion needs no spin-reversal hypothesis. -/
theorem higher_rank_zero {n : ℕ} (hn : 1 ≤ n)
    {J : Rank.Index (n+2) → Space (Probe.law η p)}
    (hs : Rank.Symmetric J) (ht : Rank.Tracefree J) (hc : Rank.Covariant limitLaw J)
    (hp : ∀ v, UniqueCFT.Radial.Primary limitLaw scaleLaw ((n:ℝ)+3) (J v)) :
    J = 0 := by
  have hcf := Probe.conformal h p
  have hJ := Rank.slice_conserved limitLaw hcf hs ht hc hp
  have hu := Shear.Element.magnetic_primary limitLaw hcf (magnet_facts h p ha).2.2.1
  obtain ⟨χ, hχ⟩ := Odd.exists_cutoff
  apply Rank.zero_of_flux h p ha hs ht hc hp hχ
  · exact fun hr hb => constant_charge_zero h p ha hn hs ht hc hp hχ hr hb
  intro s hr hb
  exact skew_of_constant limitLaw hcf hJ hc hp hu hχ hr hb
    (constant_charge_zero h p ha hn hs ht hc hp hχ hr hb)

/-- No nonzero spin-even symmetric traceless primary of spin ℓ ≥ 3
has energy ℓ + 1. Covariance is imposed only for proper rotations. -/
theorem even_primary_zero (ℓ : ℕ) (hℓ : 3 ≤ ℓ)
    (J : Rank.Index ℓ → Space (Probe.law η p))
    (hs : Rank.Symmetric J) (ht : Rank.Tracefree J) (hc : Rank.Covariant limitLaw J)
    (_he : ∀ v, UniqueCFT.Radial.Even limitLaw (J v))
    (hp : ∀ v, UniqueCFT.Radial.Primary limitLaw scaleLaw ((ℓ:ℝ)+1) (J v)) :
    J = 0 := by
  obtain ⟨n, he⟩ := Nat.exists_eq_add_of_le (show 2 ≤ ℓ by omega)
  rw [Nat.add_comm 2 n] at he
  subst ℓ
  apply higher_rank_zero h p ha (by omega : 1 ≤ n) hs ht hc
  rwa [show ((n+2 : ℕ):ℝ)+1 = (n:ℝ)+3 by push_cast; ring] at hp

end StressTensor.IsingIII.EvenCurrent
end

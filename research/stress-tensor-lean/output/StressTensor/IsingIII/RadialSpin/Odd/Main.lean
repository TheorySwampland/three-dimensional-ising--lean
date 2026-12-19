module

public import StressTensor.IsingIII.RadialSpin.Odd.Two
public import StressTensor.IsingIII.RadialSpin.Odd.Proper.Main
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Visibility
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Rotation

/-! Absence of spin-odd primary currents of every integer spin at
least two on the magnetic radial sphere. Only proper spatial rotations
are prescribed. Conservation, both magnetic charges and the stress
response are consequences of the model. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd

open UniqueCFT.Radial
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)

local notation "limitLaw" => IsFullScalingLimit.isSubsequentialScalingLimit (Probe.full h p) ha
local notation "scaleLaw" => Probe.scale h p

/-- The two displayed tensor slots are the current indices used in the
mixed flux identity. All n remaining indices are arbitrary. -/
theorem Rank.odd_zero {n : ℕ} {J : Rank.Index (n+2) → Space (Probe.law η p)}
    (hs : Rank.Symmetric J) (ht : Rank.Tracefree J) (hc : Rank.Covariant limitLaw J)
    (ho : ∀ v, spin limitLaw (J v) = -J v)
    (hp : ∀ v, UniqueCFT.Radial.Primary limitLaw scaleLaw ((n:ℝ)+3) (J v)) :
    J = 0 := by
  have hcf := Probe.conformal h p
  obtain ⟨hn, hv, hu, _⟩ := magnet_facts h p ha
  obtain ⟨χ, hχ⟩ := exists_cutoff
  refine Rank.zero_of_flux h p ha hs ht hc hp hχ ?_ ?_
  · intro s hr hb G hG
    exact Rank.constant_odd_zero limitLaw hcf hs ht hc hp ho hu hn hv hχ hr hb hG
  intro s hr hb G hG
  exact Rank.rotation_odd_zero limitLaw hcf hs ht hc hp ho hu hn hv hχ hr hb hG

/-- A nonzero symmetric traceless primary at energy ℓ + 1 and spin ℓ ≥ 2
cannot be odd under spin reversal, for any probe and vanishing mesh. -/
theorem odd_primary_zero (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (J : Rank.Index ℓ → Space (Probe.law η p))
    (hs : Rank.Symmetric J) (ht : Rank.Tracefree J) (hc : Rank.Covariant limitLaw J)
    (ho : ∀ v, spin limitLaw (J v) = -J v)
    (hp : ∀ v, UniqueCFT.Radial.Primary limitLaw scaleLaw ((ℓ:ℝ)+1) (J v)) :
    J = 0 := by
  obtain ⟨n, he⟩ := Nat.exists_eq_add_of_le hℓ
  rw [Nat.add_comm 2 n] at he
  subst ℓ
  apply Rank.odd_zero h p ha hs ht hc ho
  rwa [show ((n+2 : ℕ):ℝ)+1 = (n:ℝ)+3 by push_cast; ring] at hp

end StressTensor.IsingIII.RadialSpin.Odd

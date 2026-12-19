module

public import StressTensor.IsingIII.RadialSpin.Odd.Proper.Equivalence
public import StressTensor.IsingIII.RadialSpin.Main

/-! A single normalized generator for the proper spin-two line.
Its separated readings agree with every positive realization on the
original magnetic law. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin

open UniqueCFT.Radial
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)

local notation "limitLaw" => IsFullScalingLimit.isSubsequentialScalingLimit (Probe.full h p) ha
local notation "scaleLaw" => Probe.scale h p

/-- The generator precedes all realizations. Each candidate for the
line may independently use either the primary or the conserved condition.
The positive calibration is also witnessed explicitly. -/
theorem exists_unique_proper_stress :
    ∃! W : Tensor →ₗ[ℝ] Space (Probe.law η p), W ≠ 0 ∧
      PrimaryTensor limitLaw scaleLaw W ∧ ConservedTensor limitLaw scaleLaw W ∧
      (∀ U : Tensor →ₗ[ℝ] Space (Probe.law η p),
        PrimaryTensor limitLaw scaleLaw U ∨ ConservedTensor limitLaw scaleLaw U →
          ∃! c : ℝ, U = c • W) ∧
      Joint.Coherent (data h p ha W) ∧
      (∃ ℓ : ℝ × ℝ, 0 < ℓ.1 ∧ 0 < ℓ.2 ∧ ∃ (T : StressInsertion) (C : ℝ),
        0 < C ∧ IsStressEnergyTensor ν z η Δ ℓ T C ∧ Joint.Represents (data h p ha W) T.kernel) ∧
      ∀ {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}, (0 < ℓ.1 ∧ 0 < ℓ.2) →
        IsStressEnergyTensor ν z η Δ ℓ T C →
        Joint.Represents (data h p ha W) T.kernel ∧
        Single h p ha W T.kernel ∧ Mixed h p ha W T.kernel ∧
        ShellIntegral h p ha W T.kernel ∧ MarkedPairing h p ha W T.kernel := by
  obtain ⟨W, ⟨hn, hW, hu, hc, hr⟩, he⟩ := exists_unique_stress_multiplet h p ha
  refine ⟨W, ⟨hn, (primary_iff_multiplet h p ha).mpr hW,
    (conserved_iff_multiplet h p ha).mpr hW, ?_, hc, ?_, hr⟩, ?_⟩
  · intro U hU
    exact hu U (hU.elim (primary_iff_multiplet h p ha).mp (conserved_iff_multiplet h p ha).mp)
  · obtain ⟨_, _, _, _, ℓ, h₁, h₂, T, C, hC, hT, _⟩ := exists_realized_multiplet h p ha
    exact ⟨ℓ, h₁, h₂, T, C, hC, hT, (hr ⟨h₁, h₂⟩ hT).1⟩
  · rintro U ⟨hne, hp, _, hU, hc', _, hr'⟩
    exact he U ⟨hne, (primary_iff_multiplet h p ha).mp hp,
      fun V hV => hU V (.inl ((primary_iff_multiplet h p ha).mpr hV)), hc', hr'⟩

end StressTensor.IsingIII.RadialSpin

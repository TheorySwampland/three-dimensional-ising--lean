module

public import StressTensor.IsingIII.RadialSpin.Odd.Proper.Parity
import StressTensor.IsingIII.RadialSpin.Odd.Orientation.Main
import StressTensor.IsingIII.RadialSpin.Odd.OrientationMode.Main
import StressTensor.IsingIII.RadialSpin.Odd.Component.Proper

/-! For a proper spin-two tensor at energy three, conservation and
primarity are equivalent. On the given magnetic sphere either condition
recovers the ordinary spin-even multiplet. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin

open UniqueCFT.Radial
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}

section Law

variable {p : NormalizationTest} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {W : Tensor →ₗ[ℝ] Space μ}

theorem PrimaryTensor.conserved (hW : PrimaryTensor hμ hcf.1 W) : ConservedTensor hμ hcf.1 W :=
  ⟨hW.toProperTensor, fun A => (hW.primary A).mode,
    (Odd.proper_conserved hμ hcf hW.symmetric hW.traceless hW.primary hW.rotation).div⟩

theorem ConservedTensor.toPrimary (hW : ConservedTensor hμ hcf.1 W) : PrimaryTensor hμ hcf.1 W :=
  ⟨hW.toProperTensor,
    Odd.primary_of_inverted_conserved hμ hcf W hW.symmetric hW.traceless hW.mode
      (Odd.inverted_mirror hμ hW.rotation) hW.divergence⟩

theorem primary_iff_conserved : PrimaryTensor hμ hcf.1 W ↔ ConservedTensor hμ hcf.1 W :=
  ⟨PrimaryTensor.conserved hμ hcf, ConservedTensor.toPrimary hμ hcf⟩

theorem Multiplet.toPrimary (hW : Multiplet hμ hcf.1 W) : PrimaryTensor hμ hcf.1 W :=
  ⟨⟨hW.symmetric, hW.traceless,
    fun _ _ hij => Odd.signed_turn hμ W (ε := 1) (.inl rfl)
      (fun w _ A => by rw [one_smul, hW.mirror]) hij.ne⟩, Odd.primary_of_multiplet hμ hcf hW⟩

end Law

variable (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    {W U : Tensor →ₗ[ℝ] Space (Probe.law η p)}

local notation "limitLaw" => IsFullScalingLimit.isSubsequentialScalingLimit (Probe.full h p) ha
local notation "scaleLaw" => Probe.scale h p

theorem primary_iff_multiplet : PrimaryTensor limitLaw scaleLaw W ↔ Multiplet limitLaw scaleLaw W :=
  ⟨PrimaryTensor.multiplet h p ha, Multiplet.toPrimary limitLaw (Probe.conformal h p)⟩

theorem conserved_iff_multiplet :
    ConservedTensor limitLaw scaleLaw W ↔ Multiplet limitLaw scaleLaw W :=
  (primary_iff_conserved limitLaw (Probe.conformal h p)).symm.trans (primary_iff_multiplet h p ha)

theorem primary_proportional (hW : PrimaryTensor limitLaw scaleLaw W) (hn : W ≠ 0)
    (hU : PrimaryTensor limitLaw scaleLaw U) : ∃! c : ℝ, U = c • W :=
  proportional h p ha (hW.multiplet h p ha) hn (hU.multiplet h p ha)

theorem conserved_proportional (hW : ConservedTensor limitLaw scaleLaw W) (hn : W ≠ 0)
    (hU : ConservedTensor limitLaw scaleLaw U) : ∃! c : ℝ, U = c • W :=
  proportional h p ha ((conserved_iff_multiplet h p ha).mp hW) hn
    ((conserved_iff_multiplet h p ha).mp hU)

end StressTensor.IsingIII.RadialSpin

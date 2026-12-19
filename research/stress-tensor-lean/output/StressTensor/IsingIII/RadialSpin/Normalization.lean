module

public import StressTensor.IsingIII.RadialSpin.Identification
import StressTensor.Measurement.Triple.Probe

/-! A single nonzero stress-magnetic-magnetic reading fixes the scale
of the radial tensor line on the prescribed variance space. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin

open UniqueCFT.Radial
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z η R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}

/-- The two exterior records agree almost everywhere because the
magnetic representatives are fixed before the stress polarization. -/
theorem Single.unique {K : MixedKernel} {U W : Tensor →ₗ[ℝ] Space (Probe.law η p)}
    (su : Single h p ha U K) (sw : Single h p ha W K)
    (hu : Multiplet ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p) U)
    (hw : Multiplet ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p) W)
    (h3 : HasMagneticThreePoint Δ K) : U = W := by
  obtain ⟨hx, hy, hxy⟩ := diagonalPoint_ne
  have hs := separated_triple hx hy hxy
  obtain ⟨ρ, hρ, hr⟩ := Joint.apart_mixed hs
  obtain ⟨G, _, hG, hg⟩ := sw 2 0 _ hs ρ hρ hr
  obtain ⟨F, _, hF, hf⟩ := su 2 0 _ hs ρ hρ hr
  have he : F = G := MeasureTheory.Lp.ext (hF.trans hG.symm)
  subst F
  have hn := Measurement.component_ne h3 (Probe.dimension_pos h) 1 (.inr rfl)
  have hw' : W ≠ 0 := by
    intro h0
    apply hn
    rw [hg, h0, LinearMap.zero_apply, inner_zero_left, mul_zero]
  obtain ⟨c, rfl, _⟩ := proportional h p ha hw hw' hu
  have hc : c = 1 := by
    apply mul_right_cancel₀ hn
    rw [one_mul]
    conv_rhs => rw [hf, LinearMap.smul_apply, real_inner_smul_left _ _ c]
    rw [hg, mul_left_comm c]
  rw [hc, one_smul]

/-- The common generator exists and is fixed uniquely by the positive
realizations. A realization is constructed from the magnetic witness
to test uniqueness. -/
theorem exists_unique_common_multiplet (h : IsMagneticCFTLimit ν z η R Δ)
    (p : NormalizationTest) (ha : IsVanishingMesh a) :
    ∃! W : Tensor →ₗ[ℝ] Space (Probe.law η p), W ≠ 0 ∧
      Multiplet ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p) W ∧
      Joint.Coherent (data h p ha W) ∧
      ∀ {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}, (0 < ℓ.1 ∧ 0 < ℓ.2) →
        IsStressEnergyTensor ν z η Δ ℓ T C → Joint.Represents (data h p ha W) T.kernel := by
  obtain ⟨W, hn, hw, hcw, hrw⟩ := exists_common_multiplet h p ha
  refine ⟨W, ⟨hn, hw, hcw, hrw⟩, ?_⟩
  rintro U ⟨_, hu, hcu, hru⟩
  obtain ⟨_, _, _, _, _, h₁, h₂, _, _, _, hT, _⟩ := exists_realized_multiplet h p ha
  exact (mixed_of_represents hcu (hru ⟨h₁, h₂⟩ hT)).single.unique
    (mixed_of_represents hcw (hrw ⟨h₁, h₂⟩ hT)).single hu hw hT.magneticThreePoint

end StressTensor.IsingIII.RadialSpin

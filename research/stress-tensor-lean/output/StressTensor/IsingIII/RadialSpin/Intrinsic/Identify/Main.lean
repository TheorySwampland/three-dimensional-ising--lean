module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Identify.Proportional
public import StressTensor.IsingIII.RadialSpin.Odd.Proper.Main
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Exterior.Main

/-! The calibrated real generator simultaneously determines every complex
component array whose real and imaginary parts satisfy the conservation law. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open UniqueCFT.Radial QFTInfra.Foundation
open scoped InnerProductSpace
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)

local notation "limitLaw" => IsFullScalingLimit.isSubsequentialScalingLimit (Probe.full h p) ha
local notation "scaleLaw" => Probe.scale h p

/-- Pairing with a separated exterior magnetic family reads the same
coefficient in physical units, including the empty exterior family. -/
theorem complex_exterior {W : Tensor →ₗ[ℝ] Space (Probe.law η p)}
    (hW : Multiplet limitLaw scaleLaw W)
    (hc : Joint.Coherent (data h p ha W)) {K : MixedKernel}
    (hK : Joint.Represents (data h p ha W) K)
    {w : Fin 3 → Fin 3 → Sphere (Probe.law η p)} {c : ℂ}
    (hw : ∀ i j, w i j = c • embed (W (Matrix.single i j 1)))
    {n : ℕ} {Y : Config 2 n} (hi : Function.Injective Y) (hy : ∀ i, 1 < radius (Y i))
    (i j : Fin 3) :
    ⟪embed (exterior h p ha Y), w i j⟫_ℂ =
      c * (K 1 n ![0] Y ![Matrix.single i j 1] : ℂ) := by
  exact (complex_pairing (W := W) (w := w) hw i j (exterior h p ha Y)).trans
    (congrArg (fun r : ℝ => c * (r : ℂ))
      (exterior_stress h p ha hW hc hK hi hy (Matrix.single i j 1)))

/-- One real generator works for all component arrays and all positive
realizations. Existence of such a realization is part of the conclusion. -/
theorem exists_unique_complex_stress :
    ∃! W : Tensor →ₗ[ℝ] Space (Probe.law η p), W ≠ 0 ∧
      PrimaryTensor limitLaw scaleLaw W ∧ ConservedTensor limitLaw scaleLaw W ∧
      (∀ U : Tensor →ₗ[ℝ] Space (Probe.law η p),
        PrimaryTensor limitLaw scaleLaw U ∨ ConservedTensor limitLaw scaleLaw U →
          ∃! c : ℝ, U = c • W) ∧
      (∀ w : Fin 3 → Fin 3 → Sphere (Probe.law η p),
        ConservedTensor limitLaw scaleLaw (assemble (fun i j => re (w i j))) →
        ConservedTensor limitLaw scaleLaw (assemble (fun i j => im (w i j))) →
          ∃! c : ℂ, ∀ i j, w i j = c • embed (W (Matrix.single i j 1))) ∧
      Joint.Coherent (data h p ha W) ∧
      (∃ ℓ : ℝ × ℝ, 0 < ℓ.1 ∧ 0 < ℓ.2 ∧ ∃ (T : StressInsertion) (C : ℝ),
        0 < C ∧ IsStressEnergyTensor ν z η Δ ℓ T C ∧ Joint.Represents (data h p ha W) T.kernel) ∧
      ∀ {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}, (0 < ℓ.1 ∧ 0 < ℓ.2) →
        IsStressEnergyTensor ν z η Δ ℓ T C →
        Joint.Represents (data h p ha W) T.kernel ∧
        Single h p ha W T.kernel ∧ Mixed h p ha W T.kernel ∧
        ShellIntegral h p ha W T.kernel ∧ MarkedPairing h p ha W T.kernel := by
  obtain ⟨W, ⟨hne, hp, hc, hu, hread⟩, he⟩ := exists_unique_proper_stress h p ha
  have hW := (conserved_iff_multiplet h p ha).mp hc
  refine ⟨W, ⟨hne, hp, hc, hu, complex_proportional h p ha hW hne, hread⟩, ?_⟩
  rintro U ⟨hn', hp', hc', hu', _, hread'⟩
  exact he U ⟨hn', hp', hc', hu', hread'⟩

end StressTensor.IsingIII.RadialSpin.Intrinsic

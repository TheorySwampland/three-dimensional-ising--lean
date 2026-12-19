module

public import StressTensor.IsingIII.Generation.Theory
public import StressTensor.IsingIII.EvenPair.Main
public import StressTensor.IsingIII.FieldIdentity.Actual
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Generation.Definition

/-! The stress tensor generates the even theory in the magnetic representation.

* `P_lifts` compresses magnetic operators onto the stress sector. A single
  lift works in every spatial wedge containing a given compact set.
* `EvenPair.fixes_projection` uses these lifts and the nonzero three-point
  reading to fix products of separated magnetic windows on the vacuum.
* `P_cuts` first reduces the multiplication graphs and then passes to
  bounded odd cuts. `even_of_pairs` uses their time translates to recover
  the full even subspace.
* `generates_region` identifies the bounded algebras on the full space
  by comparing the compressed lift and the even operator on the separating
  vacuum. Transfers from the right wedge cover both kinds of region. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (JointField WightmanFamily)
open scoped Topology InnerProductSpace SchwartzMap
open UniqueCFT UniqueCFT.GNS.Spectrum
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RealTime

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (D : Source h p ha) (M : Unit.Model μ R p)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Generation
  (GeneratesEvenTheory)

/-- The field, the net and the spin flip all act on the same magnetic space. -/
theorem theory {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    GeneratesEvenTheory (D.joint M) (Parity.flip h) (Edge.localAlg R) :=
  theory_of_pairs D M hℓ hT (EvenPair.fixes_projection D M (P_lifts D M hℓ hT) hℓ hT)

end StressTensor.IsingIII.Generation

namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Generation

open QFTInfra.Foundation QFTInfra.WightmanAxiom

/-- Pure stress words generate all even vectors. The same field
generates the bounded even algebra in every wedge and double cone. -/
theorem exists_even_stress_generation (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (J : JointField 2 H Label) (W : JointDistribution 2 Label)
      (M : Set (Point 2) → VonNeumannAlgebra H),
      Realizes R Δ T.kernel J W M ∧
        ∃ Γ : H ≃ₗᵢ[ℂ] H, GeneratesEvenTheory J Γ M := by
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  obtain ⟨a, _, ha, ht⟩ := exists_seq_strictAnti_tendsto' hC
  let D := StressTensor.IsingIII.RealTime.source h p (a := a) ⟨fun n => (ha n).1, ht⟩
  let M := StressTensor.IsingIII.RealTime.Unit.model h p
  exact ⟨UniqueCFT.GNS.space R, inferInstance, inferInstance, inferInstance,
    D.joint M, D.wightman M, UniqueCFT.GNS.Spectrum.Edge.localAlg R,
    StressTensor.IsingIII.FieldIdentity.realizes D M ⟨hD, hF⟩ hT,
    StressTensor.IsingIII.Generation.Parity.flip h,
    StressTensor.IsingIII.Generation.theory D M ⟨hD, hF⟩ hT⟩

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Generation
end

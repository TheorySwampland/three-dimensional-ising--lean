module

public import StressTensor.IsingIII.Generation.Motion
public import StressTensor.IsingIII.DoubleCone.Affine.Interval

/-! One physical projection and one spin flip for the global and
local generation statements. -/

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
open QFTInfra.Foundation.Minkowski (openFutureCone)
open UniqueCFT.Diamond.Domain.Magnetic
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime (doubleCone)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Generation
  (GeneratesEvenSpace GeneratesEvenAlgebra GeneratesEvenTheory)

variable {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)

include hℓ hT

theorem generates_diamonds (hs : GeneratesEvenSpace (D.joint M) (Parity.flip h))
    (u v : Point 2) (huv : v - u ∈ openFutureCone 2) :
    GeneratesEvenAlgebra (D.joint M) (Parity.flip h) (Edge.localAlg R) (doubleCone u v) := by
  obtain ⟨S⟩ := DoubleCone.interval_right D M hℓ hT huv
  exact generates_region S.symm (boost_invariant D M hℓ hT) hs

/-- Fixing the two successive magnetic products for separated windows
suffices for generation in every region, on the full magnetic space. -/
theorem theory_of_pairs
    (hf : EvenPair.FixesSeparated M (tangent h p ha) Plane.Profile.standard (P D M)) :
    GeneratesEvenTheory (D.joint M) (Parity.flip h) (Edge.localAlg R) := by
  have hs := even_of_pairs D M hf
  exact ⟨spinFlip D M, hs, generates_wedges D M hℓ hT hs, generates_diamonds D M hℓ hT hs⟩

end StressTensor.IsingIII.Generation
end

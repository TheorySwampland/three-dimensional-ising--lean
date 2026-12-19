module

public import StressTensor.IsingIII.EvenPair.Fix
public import StressTensor.IsingIII.Generation.Even

/-! The actual stress projection fixes every separated pair of plane
windows in the original magnetic representation. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair

open UniqueCFT UniqueCFT.Diamond.Domain.Magnetic
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (D : RealTime.Source h p ha) (M : RealTime.Unit.Model μ R p)

/-- The common wedge lift is the only localization input to this step. -/
theorem fixes_projection {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}
    (hL : Generation.Wedge.Lifts R (Generation.P D M)) (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    FixesSeparated M (RealTime.tangent h p ha) Plane.Profile.standard (Generation.P D M) :=
  fixes_separated h M ha Plane.Profile.standard (Generation.P D M)
    (Generation.P_star D M) (Generation.P_idem D M) (Generation.P_vacuum D M)
    (Generation.Parity.flip_projection h D M) hL (fun _ ht => Generation.P_heat D M ht)
    (Generation.P_nonzero D M Plane.Profile.standard hℓ hT)

#check @fixes_projection
#print axioms fixes_projection

end StressTensor.IsingIII.EvenPair
end

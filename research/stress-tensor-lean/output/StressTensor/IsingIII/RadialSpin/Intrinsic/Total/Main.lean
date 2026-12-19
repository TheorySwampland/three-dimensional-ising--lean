module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Total.Chart
import StressTensor.IsingIII.RadialSpin.Intrinsic.Total.Image
import StressTensor.IsingIII.RadialSpin.Intrinsic.Chart.Point.Main
import StressTensor.IsingIII.OPE.Buffered.Magnetic

/-! The actual exterior magnetic states from the open boxes form a
separating family on the prescribed real radial sphere. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)

#check @toPhysical
#check @toPhysical_exterior
#check @OPE.Buffered.Magnetic.total_open
#check @total_of_chart
#check @separates_of_open

theorem total : Total h p ha :=
  total_of_chart h p ha (toPhysical h p ha)
    (fun {_} {_} hi hy hk => toPhysical_exterior h p ha hi hy hk)
    (separates_of_open h (OPE.Buffered.Magnetic.total_open h))

set_option pp.proofs true in
#check @total
#print axioms total

end StressTensor.IsingIII.RadialSpin.Intrinsic
end

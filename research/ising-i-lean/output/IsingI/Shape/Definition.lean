module

public import IsingI.FourPoint.Bound
public import QFTModel.Ising3D.StatisticalMechanics.Definition

/-! Translation between spin observables in the two descriptions of the same
critical free state. No distinctness of the four labels is needed. -/

@[expose] public section
noncomputable section
namespace IsingI.Shape

open QFTModel.Ising3D QFTModel.Ising3D.StatisticalMechanics
open ConstructiveQFT.Model.Ising3D.ScalingLimit (spinCorrelation)

theorem spinTwoPoint_eq (ν : CriticalState) (x y : Site) :
    spinTwoPoint ν x y = spinCorrelation ν (y - x) :=
  ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState.correlate ν x y

theorem minimumPairingProduct_eq (ν : CriticalState) (x : Fin 4 → Site) :
    minimumPairingProduct ν x = minPair ν x := by
  simp only [minimumPairingProduct, spinTwoPoint_eq, minPair, FourPoint.leastPair]

theorem neg_spinFourthCumulant_eq (ν : CriticalState) (x : Fin 4 → Site) :
    -spinFourthCumulant ν x = spinDeficit ν x := by
  change -((∫ σ, ∏ i, spinValue σ (x i) ∂ν.val.toMeasure) -
    wickSum (fun i j => spinTwoPoint ν (x i) (x j))) = _
  rw [neg_sub]
  simp only [wickSum, spinTwoPoint_eq, spinDeficit]
  rfl

end IsingI.Shape
end

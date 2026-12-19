module

import StressTensor.IsingIII.WardCharge.Observable.Main
import StressTensor.IsingIII.WardCharge.Observable.Representative
import StressTensor.IsingIII.WardCharge.Observable.Translation

/-! Type and axiom checks for the weak translation identity. -/

open StressTensor.IsingIII.WardCharge.Observable
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Observable (weak_translation_ward)

#check @annular_representative
#print axioms annular_representative

#check @translation_ward
#print axioms translation_ward

#check @weak_translation_ward
#print axioms weak_translation_ward

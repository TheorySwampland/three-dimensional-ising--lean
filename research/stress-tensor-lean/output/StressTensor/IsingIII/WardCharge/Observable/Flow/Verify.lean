module

import StressTensor.IsingIII.WardCharge.Observable.Flow.Main
import StressTensor.IsingIII.WardCharge.Observable.Flow.Realization

/-! Check the local flow and its action on integrable observations. -/

open StressTensor.IsingIII.WardCharge.Observable.Flow
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Observable.Flow (weak_conformal_ward)

#check @local_law
#print axioms local_law

#check @conformal_ward
#print axioms conformal_ward

#check @weak_conformal_ward
#print axioms weak_conformal_ward

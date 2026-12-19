module

import StressTensor.IsingIII.WardCharge.Conformal.Main
import StressTensor.IsingIII.WardCharge.Conformal.Curve.Main
import StressTensor.IsingIII.WardCharge.Conformal.Global.Main
import StressTensor.IsingIII.WardCharge.Conformal.Magnetic
import StressTensor.IsingIII.WardCharge.Conformal.PairLimit
import StressTensor.IsingIII.WardCharge.Conformal.Potential
import StressTensor.IsingIII.WardCharge.Conformal.Relabel
import StressTensor.IsingIII.WardCharge.Conformal.Limit
import StressTensor.IsingIII.WardCharge.Conformal.Exterior
import StressTensor.IsingIII.WardCharge.Conformal.Total
import StressTensor.IsingIII.WardCharge.Conformal.Induction

/-! Joint check of the conformal motion, local fusion and the two
separated charges. -/

open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge
open StressTensor.IsingIII.WardCharge.Conformal

#check @has_orbit
#print axioms has_orbit

#check @globalAction_zero
#print axioms globalAction_zero

#check @charge_action
#print axioms charge_action

#check @charge_reindex
#print axioms charge_reindex

#check @tendsto_chargePair
#print axioms tendsto_chargePair

#check @tendsto_potentialPair
#print axioms tendsto_potentialPair

#check @transfer_derivative
#print axioms transfer_derivative

#check @exterior_ward
#print axioms exterior_ward

#check @total_zero
#print axioms total_zero

#check @local_ward
#print axioms local_ward

#check @ward_of_stress
#print axioms ward_of_stress

#check @magnetic_conformal_charge
#print axioms magnetic_conformal_charge

#check @stress_conformal_charge
#print axioms stress_conformal_charge

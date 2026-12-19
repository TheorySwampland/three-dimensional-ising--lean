module

import StressTensor.IsingIII.WardCharge.Main
import StressTensor.IsingIII.WardCharge.Enclosed
import StressTensor.IsingIII.WardCharge.Induction

/-! The three dilation charges and the intermediate Ward and fusion steps. -/

open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.DilationCharge
open StressTensor.IsingIII.WardCharge

#check @integral_action
#print axioms integral_action

#check @charge_action
#print axioms charge_action

#check @pair_charge_limit
#print axioms pair_charge_limit

#check @enclosed_derivative
#print axioms enclosed_derivative

#check @enclosed_stress
#print axioms enclosed_stress

#check @stress_induction
#print axioms stress_induction

#check @magnetic_dilation_charge
#print axioms magnetic_dilation_charge

#check @mixed_magnetic_dilation_charge
#print axioms mixed_magnetic_dilation_charge

#check @stress_dilation_charge
#print axioms stress_dilation_charge

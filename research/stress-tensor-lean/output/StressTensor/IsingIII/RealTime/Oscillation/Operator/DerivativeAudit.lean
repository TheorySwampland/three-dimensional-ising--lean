module

import StressTensor.IsingIII.RealTime.Oscillation.Operator.Derivative
import StressTensor.IsingIII.RealTime.Oscillation.Operator.Real

open StressTensor.IsingIII.RealTime.Oscillation

set_option pp.proofs true

#check @StressTensor.IsingIII.RealTime.Oscillation.complexify_shift
#check @StressTensor.IsingIII.RealTime.Oscillation.complexify_derivative
#check @StressTensor.IsingIII.RealTime.Oscillation.translation_deriv
#check @StressTensor.IsingIII.RealTime.Oscillation.translation_energy
#check @StressTensor.IsingIII.RealTime.Oscillation.operator_energy
#check @StressTensor.IsingIII.RealTime.Oscillation.complexify_seminorm
#check @StressTensor.IsingIII.RealTime.Oscillation.conjugate_seminorm
#check @StressTensor.IsingIII.RealTime.Oscillation.testSize_complexify
#check @StressTensor.IsingIII.RealTime.Oscillation.testSize_conjugate
#check @StressTensor.IsingIII.RealTime.Oscillation.operator_real_bound

#print axioms StressTensor.IsingIII.RealTime.Oscillation.complexify_shift
#print axioms StressTensor.IsingIII.RealTime.Oscillation.complexify_derivative
#print axioms StressTensor.IsingIII.RealTime.Oscillation.translation_deriv
#print axioms StressTensor.IsingIII.RealTime.Oscillation.translation_energy
#print axioms StressTensor.IsingIII.RealTime.Oscillation.operator_energy
#print axioms StressTensor.IsingIII.RealTime.Oscillation.complexify_seminorm
#print axioms StressTensor.IsingIII.RealTime.Oscillation.conjugate_seminorm
#print axioms StressTensor.IsingIII.RealTime.Oscillation.testSize_complexify
#print axioms StressTensor.IsingIII.RealTime.Oscillation.testSize_conjugate
#print axioms StressTensor.IsingIII.RealTime.Oscillation.operator_real_bound

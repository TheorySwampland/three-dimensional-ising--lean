module

import StressTensor.IsingIII.RealTime.Joint.Window

open StressTensor.IsingIII.RealTime

set_option pp.proofs true

#check @StressTensor.IsingIII.RealTime.Source.windowBlock
#check @StressTensor.IsingIII.RealTime.Source.windowSize
#check @StressTensor.IsingIII.RealTime.Source.window_controlled
#check @StressTensor.IsingIII.RealTime.Source.window_apply
#check @StressTensor.IsingIII.RealTime.Source.smear_operator
#check @StressTensor.IsingIII.RealTime.Source.window_affiliated
#check @StressTensor.IsingIII.RealTime.Source.smear_affiliated

#print axioms StressTensor.IsingIII.RealTime.Source.windowBlock
#print axioms StressTensor.IsingIII.RealTime.Source.windowSize
#print axioms StressTensor.IsingIII.RealTime.Source.window_controlled
#print axioms StressTensor.IsingIII.RealTime.Source.window_apply
#print axioms StressTensor.IsingIII.RealTime.Source.smear_operator
#print axioms StressTensor.IsingIII.RealTime.Source.window_affiliated
#print axioms StressTensor.IsingIII.RealTime.Source.smear_affiliated

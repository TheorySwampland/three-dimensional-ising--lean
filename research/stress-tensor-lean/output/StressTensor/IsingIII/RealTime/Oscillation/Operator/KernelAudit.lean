module

import StressTensor.IsingIII.RealTime.Oscillation.Operator.Kernel

open StressTensor.IsingIII.RealTime.Oscillation

set_option pp.proofs true

#check @StressTensor.IsingIII.RealTime.Oscillation.strong_apply
#check @StressTensor.IsingIII.RealTime.Oscillation.trajectory
#check @StressTensor.IsingIII.RealTime.Oscillation.trajectory_continuous
#check @StressTensor.IsingIII.RealTime.Oscillation.trajectory_norm
#check @StressTensor.IsingIII.RealTime.Oscillation.trajectory_integrable
#check @StressTensor.IsingIII.RealTime.Oscillation.trajectory_inner
#check @StressTensor.IsingIII.RealTime.Oscillation.matrix_integrable
#check @StressTensor.IsingIII.RealTime.Oscillation.integrated_inner

#print axioms StressTensor.IsingIII.RealTime.Oscillation.strong_apply
#print axioms StressTensor.IsingIII.RealTime.Oscillation.trajectory
#print axioms StressTensor.IsingIII.RealTime.Oscillation.trajectory_continuous
#print axioms StressTensor.IsingIII.RealTime.Oscillation.trajectory_norm
#print axioms StressTensor.IsingIII.RealTime.Oscillation.trajectory_integrable
#print axioms StressTensor.IsingIII.RealTime.Oscillation.trajectory_inner
#print axioms StressTensor.IsingIII.RealTime.Oscillation.matrix_integrable
#print axioms StressTensor.IsingIII.RealTime.Oscillation.integrated_inner

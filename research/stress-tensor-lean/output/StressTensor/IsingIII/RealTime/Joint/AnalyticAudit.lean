module

import StressTensor.IsingIII.RealTime.Joint.Analytic

open StressTensor.IsingIII.RealTime

set_option pp.proofs true

#check @StressTensor.IsingIII.RealTime.Kernel.mixed_compact_bound
#check @StressTensor.IsingIII.RealTime.Kernel.displace_continuous
#check @StressTensor.IsingIII.RealTime.Kernel.mixed_integrable
#check @StressTensor.IsingIII.RealTime.Kernel.differentiable_integral
#check @StressTensor.IsingIII.RealTime.Kernel.wick_lift
#check @StressTensor.IsingIII.RealTime.Kernel.pairing_mixed

#print axioms StressTensor.IsingIII.RealTime.Kernel.mixed_compact_bound
#print axioms StressTensor.IsingIII.RealTime.Kernel.displace_continuous
#print axioms StressTensor.IsingIII.RealTime.Kernel.mixed_integrable
#print axioms StressTensor.IsingIII.RealTime.Kernel.differentiable_integral
#print axioms StressTensor.IsingIII.RealTime.Kernel.wick_lift
#print axioms StressTensor.IsingIII.RealTime.Kernel.pairing_mixed

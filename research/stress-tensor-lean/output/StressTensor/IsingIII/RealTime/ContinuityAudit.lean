module

import StressTensor.IsingIII.RealTime.Continuity

open StressTensor.IsingIII.RealTime

set_option pp.proofs true

#check @StressTensor.IsingIII.RealTime.packet_continuous
#check @StressTensor.IsingIII.RealTime.multiplier_continuous
#check @StressTensor.IsingIII.RealTime.Source.bare_continuous
#check @StressTensor.IsingIII.RealTime.Source.gap_continuous
#check @StressTensor.IsingIII.RealTime.Source.block_continuous

#print axioms StressTensor.IsingIII.RealTime.packet_continuous
#print axioms StressTensor.IsingIII.RealTime.multiplier_continuous
#print axioms StressTensor.IsingIII.RealTime.Source.bare_continuous
#print axioms StressTensor.IsingIII.RealTime.Source.gap_continuous
#print axioms StressTensor.IsingIII.RealTime.Source.block_continuous

module

import StressTensor.IsingIII.RealTime.Band.Core

/-! Check the cutoff and projection lemmas used by the band estimates. -/

set_option pp.proofs true

#check @StressTensor.IsingIII.RealTime.Band.exists_below
#check @StressTensor.IsingIII.RealTime.Band.mask
#check @StressTensor.IsingIII.RealTime.Band.mask_compact
#check @StressTensor.IsingIII.RealTime.Band.mask_one
#check @StressTensor.IsingIII.RealTime.Band.mask_fixed
#check @StressTensor.IsingIII.RealTime.Band.inverseTest
#check @StressTensor.IsingIII.RealTime.Band.inverseTest_compact
#check @StressTensor.IsingIII.RealTime.Band.inverseTest_norm
#check @StressTensor.IsingIII.RealTime.Band.angular
#check @StressTensor.IsingIII.RealTime.Band.angular_nonneg
#check @StressTensor.IsingIII.RealTime.Band.Below
#check @StressTensor.IsingIII.RealTime.Band.source
#check @StressTensor.IsingIII.RealTime.Band.closed_low
#check @StressTensor.IsingIII.RealTime.Band.mem_low
#check @StressTensor.IsingIII.RealTime.Band.low_le
#check @StressTensor.IsingIII.RealTime.Band.closed_space
#check @StressTensor.IsingIII.RealTime.Band.ortho_lt
#check @StressTensor.IsingIII.RealTime.Band.low_ext
#check @StressTensor.IsingIII.RealTime.Band.weight_nonneg
#check @StressTensor.IsingIII.RealTime.Band.rotation
#check @StressTensor.IsingIII.RealTime.Band.wave
#check @StressTensor.IsingIII.RealTime.Band.center
#check @StressTensor.IsingIII.RealTime.Band.wave_zero
#check @StressTensor.IsingIII.RealTime.Band.wave_norm
#check @StressTensor.IsingIII.RealTime.Band.rotation_deriv
#check @StressTensor.IsingIII.RealTime.Band.V_eq
#check @StressTensor.IsingIII.RealTime.Band.ramp
#check @StressTensor.IsingIII.RealTime.Band.cut
#check @StressTensor.IsingIII.RealTime.Band.compact_cut
#check @StressTensor.IsingIII.RealTime.Band.cut_one
#check @StressTensor.IsingIII.RealTime.Band.cut_zero
#check @StressTensor.IsingIII.RealTime.Band.edge
#check @StressTensor.IsingIII.RealTime.Band.edge_pos
#check @StressTensor.IsingIII.RealTime.Band.edge_lt
#check @StressTensor.IsingIII.RealTime.Band.lt_edge
#check @StressTensor.IsingIII.RealTime.Band.le_edge
#check @StressTensor.IsingIII.RealTime.Band.edge_le
#check @StressTensor.IsingIII.RealTime.Band.cut_fixed
#check @StressTensor.IsingIII.RealTime.Band.time_time
#check @StressTensor.IsingIII.RealTime.Band.time_inner

#print axioms StressTensor.IsingIII.RealTime.Band.exists_below
#print axioms StressTensor.IsingIII.RealTime.Band.mask
#print axioms StressTensor.IsingIII.RealTime.Band.mask_compact
#print axioms StressTensor.IsingIII.RealTime.Band.mask_one
#print axioms StressTensor.IsingIII.RealTime.Band.mask_fixed
#print axioms StressTensor.IsingIII.RealTime.Band.inverseTest
#print axioms StressTensor.IsingIII.RealTime.Band.inverseTest_compact
#print axioms StressTensor.IsingIII.RealTime.Band.inverseTest_norm
#print axioms StressTensor.IsingIII.RealTime.Band.angular
#print axioms StressTensor.IsingIII.RealTime.Band.angular_nonneg
#print axioms StressTensor.IsingIII.RealTime.Band.Below
#print axioms StressTensor.IsingIII.RealTime.Band.source
#print axioms StressTensor.IsingIII.RealTime.Band.closed_low
#print axioms StressTensor.IsingIII.RealTime.Band.mem_low
#print axioms StressTensor.IsingIII.RealTime.Band.low_le
#print axioms StressTensor.IsingIII.RealTime.Band.closed_space
#print axioms StressTensor.IsingIII.RealTime.Band.ortho_lt
#print axioms StressTensor.IsingIII.RealTime.Band.low_ext
#print axioms StressTensor.IsingIII.RealTime.Band.weight_nonneg
#print axioms StressTensor.IsingIII.RealTime.Band.rotation
#print axioms StressTensor.IsingIII.RealTime.Band.wave
#print axioms StressTensor.IsingIII.RealTime.Band.center
#print axioms StressTensor.IsingIII.RealTime.Band.wave_zero
#print axioms StressTensor.IsingIII.RealTime.Band.wave_norm
#print axioms StressTensor.IsingIII.RealTime.Band.rotation_deriv
#print axioms StressTensor.IsingIII.RealTime.Band.V_eq
#print axioms StressTensor.IsingIII.RealTime.Band.ramp
#print axioms StressTensor.IsingIII.RealTime.Band.cut
#print axioms StressTensor.IsingIII.RealTime.Band.compact_cut
#print axioms StressTensor.IsingIII.RealTime.Band.cut_one
#print axioms StressTensor.IsingIII.RealTime.Band.cut_zero
#print axioms StressTensor.IsingIII.RealTime.Band.edge
#print axioms StressTensor.IsingIII.RealTime.Band.edge_pos
#print axioms StressTensor.IsingIII.RealTime.Band.edge_lt
#print axioms StressTensor.IsingIII.RealTime.Band.lt_edge
#print axioms StressTensor.IsingIII.RealTime.Band.le_edge
#print axioms StressTensor.IsingIII.RealTime.Band.edge_le
#print axioms StressTensor.IsingIII.RealTime.Band.cut_fixed
#print axioms StressTensor.IsingIII.RealTime.Band.time_time
#print axioms StressTensor.IsingIII.RealTime.Band.time_inner

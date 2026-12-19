module

import StressTensor.IsingIII.RealTime.Form

open StressTensor.IsingIII.RealTime

set_option pp.proofs true

#check @StressTensor.IsingIII.RealTime.evolution
#check @StressTensor.IsingIII.RealTime.spectrum
#check @StressTensor.IsingIII.RealTime.heat_cancel
#check @StressTensor.IsingIII.RealTime.Source.gap
#check @StressTensor.IsingIII.RealTime.Source.gap_inner
#check @StressTensor.IsingIII.RealTime.Source.gap_integral
#check @StressTensor.IsingIII.RealTime.Source.gap_hermitian
#check @StressTensor.IsingIII.RealTime.Source.gap_adjoint
#check @StressTensor.IsingIII.RealTime.Source.gap_shorten
#check @StressTensor.IsingIII.RealTime.Source.gap_compatible
#check @StressTensor.IsingIII.RealTime.Source.cost
#check @StressTensor.IsingIII.RealTime.Source.cost_pos
#check @StressTensor.IsingIII.RealTime.Source.gap_bound

#print axioms StressTensor.IsingIII.RealTime.evolution
#print axioms StressTensor.IsingIII.RealTime.spectrum
#print axioms StressTensor.IsingIII.RealTime.heat_cancel
#print axioms StressTensor.IsingIII.RealTime.Source.gap
#print axioms StressTensor.IsingIII.RealTime.Source.gap_inner
#print axioms StressTensor.IsingIII.RealTime.Source.gap_integral
#print axioms StressTensor.IsingIII.RealTime.Source.gap_hermitian
#print axioms StressTensor.IsingIII.RealTime.Source.gap_adjoint
#print axioms StressTensor.IsingIII.RealTime.Source.gap_shorten
#print axioms StressTensor.IsingIII.RealTime.Source.gap_compatible
#print axioms StressTensor.IsingIII.RealTime.Source.cost
#print axioms StressTensor.IsingIII.RealTime.Source.cost_pos
#print axioms StressTensor.IsingIII.RealTime.Source.gap_bound

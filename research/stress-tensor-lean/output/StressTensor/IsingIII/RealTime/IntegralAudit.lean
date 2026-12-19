module

import StressTensor.IsingIII.RealTime.Integral

open StressTensor.IsingIII.RealTime

set_option pp.proofs true

#check @StressTensor.IsingIII.RealTime.PointMatrix.integrand
#check @StressTensor.IsingIII.RealTime.PointMatrix.integrand_mem
#check @StressTensor.IsingIII.RealTime.PointMatrix.integrand_sum
#check @StressTensor.IsingIII.RealTime.PointMatrix.wave_integrable
#check @StressTensor.IsingIII.RealTime.PointMatrix.field_prod
#check @StressTensor.IsingIII.RealTime.PointMatrix.field_integral
#check @StressTensor.IsingIII.RealTime.PointMatrix.field_spacetime
#check @StressTensor.IsingIII.RealTime.PointMatrix.field_heat
#check @StressTensor.IsingIII.RealTime.Source.stress_integral
#check @StressTensor.IsingIII.RealTime.Source.stress_heat

#print axioms StressTensor.IsingIII.RealTime.PointMatrix.integrand
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.integrand_mem
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.integrand_sum
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.wave_integrable
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.field_prod
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.field_integral
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.field_spacetime
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.field_heat
#print axioms StressTensor.IsingIII.RealTime.Source.stress_integral
#print axioms StressTensor.IsingIII.RealTime.Source.stress_heat

module

import StressTensor.IsingIII.RealTime.Oscillation.Field.Curve

open StressTensor.IsingIII.RealTime.PointMatrix

set_option pp.proofs true

#check @StressTensor.IsingIII.RealTime.PointMatrix.test_slope
#check @StressTensor.IsingIII.RealTime.PointMatrix.translated_test_deriv
#check @StressTensor.IsingIII.RealTime.PointMatrix.field_slope_zero
#check @StressTensor.IsingIII.RealTime.PointMatrix.field_slope
#check @StressTensor.IsingIII.RealTime.PointMatrix.field_deriv
#check @StressTensor.IsingIII.RealTime.PointMatrix.field_iterated
#check @StressTensor.IsingIII.RealTime.PointMatrix.translated_smooth

#print axioms StressTensor.IsingIII.RealTime.PointMatrix.test_slope
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.translated_test_deriv
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.field_slope_zero
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.field_slope
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.field_deriv
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.field_iterated
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.translated_smooth

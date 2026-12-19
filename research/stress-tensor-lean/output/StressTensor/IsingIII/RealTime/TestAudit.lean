module

import StressTensor.IsingIII.RealTime.Test

open StressTensor.IsingIII.RealTime

set_option pp.proofs true

#check @StressTensor.IsingIII.RealTime.PointMatrix.test_add
#check @StressTensor.IsingIII.RealTime.PointMatrix.test_smul
#check @StressTensor.IsingIII.RealTime.PointMatrix.test
#check @StressTensor.IsingIII.RealTime.PointMatrix.test_apply
#check @StressTensor.IsingIII.RealTime.PointMatrix.test_continuous
#check @StressTensor.IsingIII.RealTime.PointMatrix.test_zero
#check @StressTensor.IsingIII.RealTime.PointMatrix.test_sub
#check @StressTensor.IsingIII.RealTime.PointMatrix.test_tendsto
#check @StressTensor.IsingIII.RealTime.PointMatrix.closable
#check @StressTensor.IsingIII.RealTime.PointMatrix.closed
#check @StressTensor.IsingIII.RealTime.PointMatrix.core
#check @StressTensor.IsingIII.RealTime.PointMatrix.Hermitian
#check @StressTensor.IsingIII.RealTime.PointMatrix.Hermitian.smear
#check @StressTensor.IsingIII.RealTime.PointMatrix.Hermitian.pair
#check @StressTensor.IsingIII.RealTime.PointMatrix.Hermitian.formal
#check @StressTensor.IsingIII.RealTime.PointMatrix.Hermitian.symmetric
#check @StressTensor.IsingIII.RealTime.PointMatrix.Hermitian.closure
#check @StressTensor.IsingIII.RealTime.Source.hermitian

#print axioms StressTensor.IsingIII.RealTime.PointMatrix.test_add
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.test_smul
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.test
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.test_apply
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.test_continuous
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.test_zero
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.test_sub
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.test_tendsto
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.closable
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.closed
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.core
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.Hermitian
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.Hermitian.smear
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.Hermitian.pair
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.Hermitian.formal
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.Hermitian.symmetric
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.Hermitian.closure
#print axioms StressTensor.IsingIII.RealTime.Source.hermitian

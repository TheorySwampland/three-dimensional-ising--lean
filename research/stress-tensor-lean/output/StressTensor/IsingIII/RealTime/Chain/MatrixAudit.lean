module

import StressTensor.IsingIII.RealTime.Chain.Matrix

open StressTensor.IsingIII.RealTime.Chain

set_option pp.proofs true

#check @magneticBlock
#check @magneticBlock_inner
#check @magneticBlock_at
#check @magneticBlock_heat
#check @magneticBlock_hermitian
#check @magneticBlock_input
#check @magneticBlock_output
#check @magneticBlock_continuous
#check @magneticBlockCost
#check @magneticBlockCost_pos
#check @magneticBlock_bound
#check @magneticMatrix
#check @magneticMatrix_heat
#check @magneticField
#check @magneticField_smooth
#check @magneticField_loss

#print axioms magneticBlock
#print axioms magneticBlock_inner
#print axioms magneticBlock_at
#print axioms magneticBlock_heat
#print axioms magneticBlock_hermitian
#print axioms magneticBlock_input
#print axioms magneticBlock_output
#print axioms magneticBlock_continuous
#print axioms magneticBlockCost
#print axioms magneticBlockCost_pos
#print axioms magneticBlock_bound
#print axioms magneticMatrix
#print axioms magneticMatrix_heat
#print axioms magneticField
#print axioms magneticField_smooth
#print axioms magneticField_loss

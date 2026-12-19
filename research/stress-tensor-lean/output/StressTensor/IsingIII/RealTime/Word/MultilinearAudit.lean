module

import StressTensor.IsingIII.RealTime.Word.Multilinear

open StressTensor.IsingIII.RealTime.Word

set_option pp.proofs true

#check @StressTensor.IsingIII.RealTime.Word.vector_add
#check @StressTensor.IsingIII.RealTime.Word.vector_smul
#check @StressTensor.IsingIII.RealTime.Word.graphMultilinear
#check @StressTensor.IsingIII.RealTime.Word.graphMultilinear_apply
#check @StressTensor.IsingIII.RealTime.Word.multilinear
#check @StressTensor.IsingIII.RealTime.Word.multilinear_apply

#print axioms StressTensor.IsingIII.RealTime.Word.vector_add
#print axioms StressTensor.IsingIII.RealTime.Word.vector_smul
#print axioms StressTensor.IsingIII.RealTime.Word.graphMultilinear
#print axioms StressTensor.IsingIII.RealTime.Word.graphMultilinear_apply
#print axioms StressTensor.IsingIII.RealTime.Word.multilinear
#print axioms StressTensor.IsingIII.RealTime.Word.multilinear_apply

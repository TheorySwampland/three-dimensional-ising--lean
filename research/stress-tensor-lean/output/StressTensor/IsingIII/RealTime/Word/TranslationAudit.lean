module

import StressTensor.IsingIII.RealTime.Word.Translation

open StressTensor.IsingIII.RealTime.Word

set_option pp.proofs true

#check @StressTensor.IsingIII.RealTime.Word.translation_gap
#check @StressTensor.IsingIII.RealTime.Word.translate_vector
#check @StressTensor.IsingIII.RealTime.Word.translate_scalar

#print axioms StressTensor.IsingIII.RealTime.Word.translation_gap
#print axioms StressTensor.IsingIII.RealTime.Word.translate_vector
#print axioms StressTensor.IsingIII.RealTime.Word.translate_scalar

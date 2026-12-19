module

import StressTensor.IsingIII.RealTime.Schur.Main

open StressTensor.IsingIII.RealTime.Schur

set_option pp.proofs true

#check @output_finite
#check @row_summable
#check @output_absolute
#check @output

#print axioms output_finite
#print axioms row_summable
#print axioms output_absolute
#print axioms output

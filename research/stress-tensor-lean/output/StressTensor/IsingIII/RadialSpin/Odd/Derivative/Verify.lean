module

import StressTensor.IsingIII.RadialSpin.Odd.Derivative.Main

open StressTensor.IsingIII.RadialSpin.Odd

set_option pp.proofs true

#check @insert_project
#check @insert_offset
#check @insert_line_deriv

#print axioms insert_project
#print axioms insert_offset
#print axioms insert_line_deriv

#check @insert_parts
#check @weak_divergence
#print axioms insert_parts
#print axioms weak_divergence

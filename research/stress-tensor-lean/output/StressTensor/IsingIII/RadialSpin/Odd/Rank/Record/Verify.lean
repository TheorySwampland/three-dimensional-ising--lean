module

import StressTensor.IsingIII.RadialSpin.Odd.Rank.Record.Main

open StressTensor.IsingIII.RadialSpin.Odd.Rank

set_option pp.proofs true

#check @cutoff_difference
#check @cutoff_separation
#check @constant_cutoff
#check @constant_record

#print axioms cutoff_difference
#print axioms cutoff_separation
#print axioms constant_cutoff
#print axioms constant_record

#check @rotation_cutoff
#check @rotation_record
#print axioms rotation_cutoff
#print axioms rotation_record

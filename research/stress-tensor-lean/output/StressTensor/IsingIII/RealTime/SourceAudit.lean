module

import StressTensor.IsingIII.RealTime.Source

open StressTensor.IsingIII.RealTime

set_option pp.proofs true

#check @Source.mk
#check @source
#check @Source.data
#check @Source.separated
#check @Source.localized
#check @Source.translate
#check @Source.continuous
#check @Source.stress_smul
#check @Source.stress_add
#check @Source.shell_bound

#print axioms Source.mk
#print axioms source
#print axioms Source.data
#print axioms Source.separated
#print axioms Source.localized
#print axioms Source.translate
#print axioms Source.continuous
#print axioms Source.stress_smul
#print axioms Source.stress_add
#print axioms Source.shell_bound

module

import StressTensor.IsingIII.RealTime.Chain.Magnetic

open StressTensor.IsingIII.RealTime.Chain

set_option pp.proofs true

#check @probe_shift
#check @magnetic_translate
#check @magnetic_cap
#check @magnetic
#check @magnetic_eq
#check @magnetic_at

#print axioms probe_shift
#print axioms magnetic_translate
#print axioms magnetic_cap
#print axioms magnetic
#print axioms magnetic_eq
#print axioms magnetic_at

module

import StressTensor.IsingIII.RealTime.Schur.Wedge

open StressTensor.IsingIII.RealTime.Schur

set_option pp.proofs true

#check @SmoothLimit
#check @Controlled.preserve_limit
#check @motion
#check @region
#check @opposite
#check @open_opposite
#check @duality
#check @Controlled.preserve_open
#check @Controlled.wedge_affiliated
#check @Controlled.wedge_commutes
#check @Controlled.wedge_vacuum
#check @Controlled.wedge_approx

#print axioms SmoothLimit
#print axioms Controlled.preserve_limit
#print axioms motion
#print axioms region
#print axioms opposite
#print axioms open_opposite
#print axioms duality
#print axioms Controlled.preserve_open
#print axioms Controlled.wedge_affiliated
#print axioms Controlled.wedge_commutes
#print axioms Controlled.wedge_vacuum
#print axioms Controlled.wedge_approx

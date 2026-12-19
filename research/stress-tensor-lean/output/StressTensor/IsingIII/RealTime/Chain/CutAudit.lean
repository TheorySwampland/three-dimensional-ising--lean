module

import StressTensor.IsingIII.RealTime.Chain.Cut

open StressTensor.IsingIII.RealTime.Chain

set_option pp.proofs true

#check @Between
#check @Fits.mk
#check @Between.increasing
#check @Between.ordered
#check @Fits.between
#check @Fits.disjoint
#check @Between.radii
#check @exists_cuts
#check @exists_order

#print axioms Between
#print axioms Fits.mk
#print axioms Between.increasing
#print axioms Between.ordered
#print axioms Fits.between
#print axioms Fits.disjoint
#print axioms Between.radii
#print axioms exists_cuts
#print axioms exists_order

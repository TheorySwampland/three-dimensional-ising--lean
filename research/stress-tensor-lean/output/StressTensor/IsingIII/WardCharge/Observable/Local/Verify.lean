module

import StressTensor.IsingIII.WardCharge.Observable.Local.Main

/-! Check the local Ward proof from the Euclidean side integral to the
real derivative, the shared realization and the final theorem. -/

open StressTensor.IsingIII.WardCharge.Observable.Local
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward
  (exists_local_conformal_ward)

#check @Side.crossing_limit
#print axioms Side.crossing_limit

#check @Insertion.exists_scalar
#print axioms Insertion.exists_scalar

#check @Insertion.vector_eq
#print axioms Insertion.vector_eq

#check @Insertion.cut_flux
#print axioms Insertion.cut_flux

#check @magnetic_action
#print axioms magnetic_action

#check @word_action
#print axioms word_action

#check @tube_action
#print axioms tube_action

#check @cut_action
#print axioms cut_action

#check @acts
#print axioms acts

#check @exists_local_conformal_ward
#print axioms exists_local_conformal_ward

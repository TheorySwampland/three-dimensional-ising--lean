module

import StressTensor.IsingIII.Generation.Main

namespace StressTensor.IsingIII.Generation

set_option pp.proofs true

#check @Cyclic.localSpace_eq
#print axioms Cyclic.localSpace_eq

#check @orbit_eq
#print axioms orbit_eq

#check @Lift.compression_of_invariant
#print axioms Lift.compression_of_invariant

#check @P_lifts
#print axioms P_lifts

#check @P_nonzero
#print axioms P_nonzero

#check @P_cuts
#print axioms P_cuts

#check @even_of_pairs
#print axioms even_of_pairs

#check @generates_region
#print axioms generates_region

#check @theory
#print axioms theory

#check @QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Generation.exists_even_stress_generation
#print axioms QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Generation.exists_even_stress_generation

end StressTensor.IsingIII.Generation

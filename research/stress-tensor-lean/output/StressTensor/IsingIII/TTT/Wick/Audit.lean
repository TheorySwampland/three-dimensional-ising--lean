module

import StressTensor.IsingIII.TTT.Wick.Main

/-! Check the propagator, endpoint signs, pairing multiplicities, spin
traces and the two physical normalizations independently. -/

open StressTensor.IsingIII.TTT.Wick QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint

#check @propagator_scalar
#print axioms propagator_scalar
#check @spinor_propagator
#print axioms spinor_propagator
#check @jet_edge
#print axioms jet_edge
#check @endpoint_scalar
#print axioms endpoint_scalar
#check @endpoint_gamma
#print axioms endpoint_gamma
#check @scalar_improvement
#print axioms scalar_improvement
#check @card_two
#print axioms card_two
#check @card_three
#print axioms card_three
#check @spin_vertex
#print axioms spin_vertex
#check @cycle_two
#print axioms cycle_two
#check @cycle_three
#print axioms cycle_three
#check @trace4_eq
#print axioms trace4_eq
#check @trace6_eq
#print axioms trace6_eq
#check @axial_distance
#print axioms axial_distance
#check @scalar_two
#print axioms scalar_two
#check @scalar_three
#print axioms scalar_three
#check @majorana_two
#print axioms majorana_two
#check @majorana_three
#print axioms majorana_three
#check @two_point_unit
#print axioms two_point_unit
#check @three_point_unit
#print axioms three_point_unit

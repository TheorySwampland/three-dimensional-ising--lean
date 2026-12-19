module

import StressTensor.IsingIII.TTT.Wick.Identification
import StressTensor.IsingIII.TTT.Wick.Coefficient
import StressTensor.IsingIII.TTT.Wick.Structure
import StressTensor.IsingIII.TTT.Wick.Decomposition
import StressTensor.IsingIII.TTT.Wick.Axis.Main
import StressTensor.IsingIII.TTT.Wick.Scalar.Covariance
import StressTensor.IsingIII.TTT.Wick.Spin.Covariance
import StressTensor.IsingIII.TTT.Wick.Transport.Main

/-! Check the propagator, endpoint signs, pairing multiplicities, spin
traces, axial forms, covariance and the separated Wick laws. -/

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
#check @scalar_pair_axis
#print axioms scalar_pair_axis
#check @majorana_pair_axis
#print axioms majorana_pair_axis
#check @scalar_triple_axis
#print axioms scalar_triple_axis
#check @majorana_triple_axis
#print axioms majorana_triple_axis
#check @Scalar.covariant
#print axioms Scalar.covariant
#check @Spin.covariant
#print axioms Spin.covariant
#check @transport_pair
#print axioms transport_pair
#check @transport_triple
#print axioms transport_triple
#check @scalar_pair
#print axioms scalar_pair
#check @majorana_pair
#print axioms majorana_pair
#check @scalar_triple
#print axioms scalar_triple
#check @majorana_triple
#print axioms majorana_triple
#check @scalar_unique
#print axioms scalar_unique
#check @majorana_unique
#print axioms majorana_unique
#check @expansion
#print axioms expansion
#check @HasExpansion.axial_eq
#print axioms HasExpansion.axial_eq
#check @HasExpansion.coordinates
#print axioms HasExpansion.coordinates
#check @hasExpansion_iff
#print axioms hasExpansion_iff
#check @unique_expansion
#print axioms unique_expansion
#check @QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick.scalar_stress_structure
#print axioms QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick.scalar_stress_structure
#check @QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick.majorana_stress_structure
#print axioms QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick.majorana_stress_structure
#check @QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick.Decomposition.stress_wick_decomposition
#print axioms QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick.Decomposition.stress_wick_decomposition

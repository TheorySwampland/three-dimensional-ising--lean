module

import StressTensor.IsingIII.Score.Continuum
import StressTensor.IsingIII.Score.Lattice
import StressTensor.IsingIII.Score.Main

open StressTensor.IsingIII.Score

#check @gram_le_crossing
#print axioms gram_le_crossing
#check @Window.positive
#print axioms Window.positive
#check @gram_transport_bound
#print axioms gram_transport_bound
#check @gram_diagonal
#print axioms gram_diagonal
#check @gram_off_diagonal
#print axioms gram_off_diagonal
#check @matrix_bound
#print axioms matrix_bound
#check @large_response
#print axioms large_response
#check @unbounded_of_windows
#print axioms unbounded_of_windows
#check @pair_memLp
#print axioms pair_memLp
#check @UnboundedResponse.no_representative
#print axioms UnboundedResponse.no_representative
#check @mesh_gram
#print axioms mesh_gram
#check @UnboundedResponse.diverges
#print axioms UnboundedResponse.diverges
#check @QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.no_square_integrable_response
#print axioms QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.no_square_integrable_response
#check @QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.tendsto_response_second_moment
#print axioms QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.tendsto_response_second_moment

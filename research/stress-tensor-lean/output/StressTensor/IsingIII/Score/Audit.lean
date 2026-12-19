module

import StressTensor.IsingIII.Score.Main
import StressTensor.IsingIII.Score.Entropy.Main
import StressTensor.IsingIII.Score.Power.Test
import StressTensor.IsingIII.Score.Power.Main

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
#check @PositiveTest
#print axioms PositiveTest
#check @GoodFamily
#print axioms GoodFamily
#check @RowBound
#print axioms RowBound
#check @average
#print axioms average
#check @fieldRead
#print axioms fieldRead
#check @meshRead
#print axioms meshRead
#check @LinearBound
#print axioms LinearBound
#check @Controlled
#print axioms Controlled
#check @RowBound.diagonal
#print axioms RowBound.diagonal
#check @RowBound.mean
#print axioms RowBound.mean
#check @covarianceSum
#print axioms covarianceSum
#check @average_square
#print axioms average_square
#check @controlled_of_covariance
#print axioms controlled_of_covariance
#check @GoodFamily.compact
#print axioms GoodFamily.compact
#check @row_field
#print axioms row_field
#check @row_mesh
#print axioms row_mesh
#check @GoodFamily.field_covariance
#print axioms GoodFamily.field_covariance
#check @GoodFamily.mesh_covariance
#print axioms GoodFamily.mesh_covariance
#check @GoodFamily.mesh_lower
#print axioms GoodFamily.mesh_lower
#check @small_exp_of_square
#print axioms small_exp_of_square
#check @average_exponential
#print axioms average_exponential
#check @GoodFamily.field_control
#print axioms GoodFamily.field_control
#check @GoodFamily.mesh_control
#print axioms GoodFamily.mesh_control
#check @QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Entropy.no_integrable_score
#print axioms QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Entropy.no_integrable_score
#check @QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Entropy.tendsto_score_entropy
#print axioms QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Entropy.tendsto_score_entropy
#check @real_lpNorm
#print axioms real_lpNorm
#check @lpNorm_zero_of_exponential
#print axioms lpNorm_zero_of_exponential
#check @controlled_norm_zero
#print axioms controlled_norm_zero
#check @fieldAverage
#print axioms fieldAverage
#check @meshAverage
#print axioms meshAverage
#check @VanishesInLp
#print axioms VanishesInLp
#check @exists_vanishing_tests
#print axioms exists_vanishing_tests
#check @no_lp_score
#print axioms no_lp_score
#check @tendsto_score_power
#print axioms tendsto_score_power
#check @tendsto_score_norm
#print axioms tendsto_score_norm

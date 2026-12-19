module

import StressTensor.IsingIII.Score.Sparse.Construction
import StressTensor.IsingIII.Score.Sparse.Main
import StressTensor.IsingIII.Score.Sparse.Response
import StressTensor.IsingIII.Score.Sparse.Growth

open StressTensor.IsingIII.Score.Sparse

#check @continuous_bit
#print axioms continuous_bit
#check @continuous_mark
#print axioms continuous_mark
#check @bit_toggle
#print axioms bit_toggle
#check @bit_flip
#print axioms bit_flip
#check @abs_bit_le
#print axioms abs_bit_le
#check @close_back
#print axioms close_back
#check @bit_local
#print axioms bit_local
#check @bit_fixed
#print axioms bit_fixed
#check @spaced.disjoint
#print axioms spaced.disjoint
#check @spaced.remote
#print axioms spaced.remote
#check @continuous_factor
#print axioms continuous_factor
#check @continuous_weightOf
#print axioms continuous_weightOf
#check @weightOf_nonneg
#print axioms weightOf_nonneg
#check @Layout.locality
#print axioms Layout.locality
#check @Layout.flip
#print axioms Layout.flip
#check @signedSite
#print axioms signedSite
#check @Weight
#print axioms Weight
#check @IsLocalWeight
#print axioms IsLocalWeight
#check @template
#print axioms template
#check @spinPolynomials
#print axioms spinPolynomials
#check @Apart
#print axioms Apart
#check @Matches
#print axioms Matches
#check @tested
#print axioms tested
#check @Vanishes
#print axioms Vanishes
#check @Layout.erase
#print axioms Layout.erase
#check @Layout.mean
#print axioms Layout.mean
#check @apart_disjoint
#print axioms apart_disjoint
#check @Layout.outside
#print axioms Layout.outside
#check @erase_many
#print axioms erase_many
#check @Layout.unused
#print axioms Layout.unused
#check @tensor_fixed
#print axioms tensor_fixed
#check @erase_monomial
#print axioms erase_monomial
#check @polynomial_extension
#print axioms polynomial_extension
#check @erase_polynomial
#print axioms erase_polynomial
#check @rangeOf
#print axioms rangeOf
#check @sparseWeight
#print axioms sparseWeight
#check @local_weight
#print axioms local_weight
#check @weight_mean
#print axioms weight_mean
#check @exact_degree
#print axioms exact_degree
#check @weight_matches
#print axioms weight_matches
#check @QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Sparse.exists_sparse_template
#print axioms QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Sparse.exists_sparse_template
#check @integral_tested
#print axioms integral_tested
#check @Matches.integral_contact
#print axioms Matches.integral_contact
#check @Matches.centered
#print axioms Matches.centered
#check @Matches.tendsto_smeared
#print axioms Matches.tendsto_smeared
#check @Matches.strain_response
#print axioms Matches.strain_response
#check @Matches.strain_memLp
#print axioms Matches.strain_memLp
#check @Matches.strain_entropy
#print axioms Matches.strain_entropy
#check @Matches.strain_norm
#print axioms Matches.strain_norm
#check @IsLocalWeight.large_value
#print axioms IsLocalWeight.large_value
#check @IsLocalWeight.range_diverges
#print axioms IsLocalWeight.range_diverges

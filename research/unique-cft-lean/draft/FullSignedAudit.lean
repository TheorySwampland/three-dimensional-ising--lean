import UniqueCFT.Lattice.Signed.Amplify
import UniqueCFT.Lattice.Signed.Table
import UniqueCFT.Analysis.Fusion.Average

open UniqueCFT UniqueCFT.Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit

#print axioms UniqueCFT.Fusion.paired_upper
#print axioms UniqueCFT.Fusion.paired_variance
#print axioms UniqueCFT.minor_decay
#print axioms UniqueCFT.Mixing.minor_composition
#print axioms UniqueCFT.Entropy.Transfer.Markov.minor_bound
#print axioms UniqueCFT.Mixing.spinCov_shell
#print axioms UniqueCFT.Mixing.exists_prediction_centered
#print axioms UniqueCFT.Mixing.SignedDeterminantAt.compose
#print axioms UniqueCFT.Mixing.signedDeterminant_of_unit
#print axioms UniqueCFT.Mixing.BoundedShell.small
#print axioms UniqueCFT.Mixing.BoundedShell.power

example (ν : CriticalState) (h : BoundedShell ν) : SignedDeterminant ν :=
  h.power

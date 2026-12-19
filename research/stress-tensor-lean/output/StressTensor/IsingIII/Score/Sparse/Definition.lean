module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Sparse.Definition

/-! The local construction uses the signed lattice action, polynomial span
and exact matching condition of the probability statement. -/

@[expose] public section
namespace StressTensor.IsingIII.Score.Sparse

export QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Sparse
  (signedSite Weight template spinPolynomials Apart tested)

abbrev IsLocalWeight := QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Sparse.IsLocalWeight
abbrev Matches := QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Sparse.Matches
abbrev Vanishes := QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Sparse.Vanishes

end StressTensor.IsingIII.Score.Sparse

module

public import UniqueCFT.Lattice.Fusion.Proof
public import UniqueCFT.Lattice.Fusion.OuterProduct

/-! The signed two-by-two determinant bound on the critical lattice.
No parity, normalization or scaling law is assumed of the four tests. -/

@[expose] public section
namespace UniqueCFT.Mixing

open QFTModel.Ising3D

theorem signedDeterminant (ν : CriticalState) : SignedDeterminant ν :=
  (Fusion.pairApproximation ν).signed

end UniqueCFT.Mixing

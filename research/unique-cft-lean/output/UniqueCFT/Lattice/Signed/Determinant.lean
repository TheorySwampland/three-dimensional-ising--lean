module

public import UniqueCFT.Lattice.Signed.Quotient
public import UniqueCFT.Lattice.Signed.SinhLimit
public import UniqueCFT.Lattice.Signed.Amplify
public import UniqueCFT.Lattice.Signed.Approximation
public import UniqueCFT.Lattice.SignedPivot.Approximation

/-!
# From two magnetic probes to all signed local readings

The finite lists obtained from the fixed annulus are chosen after
fixing a precision. Their lengths and coefficient bounds disappear
in the limit. The final power gain comes from composing shells.
-/

@[expose] public section
namespace UniqueCFT.Mixing

open QFTModel.Ising3D

variable {ν : CriticalState}

theorem SinhDeterminant.signed (hs : SinhDeterminant ν) : SignedDeterminant ν := by
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  exact ((SignedPivot.finite_readings ν p).bounded hs).power

theorem SinhQuotientApproximation.signed (hs : SinhQuotientApproximation ν) :
    SignedDeterminant ν := hs.approximation.determinant.signed

end UniqueCFT.Mixing

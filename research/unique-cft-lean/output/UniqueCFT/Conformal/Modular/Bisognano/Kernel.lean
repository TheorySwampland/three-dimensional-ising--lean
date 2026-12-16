module

public import UniqueCFT.Field.Ordered.WedgePatch
public import UniqueCFT.Field.Ordered.WedgeSpectrum

/-! Boosted Fourier kernel for a wedge-ordered real word.
The frequency phase uses the same sign and normalization as the
joint GNS spectral theorem. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Bisognano

open MeasureTheory QFTInfra.Foundation

def rotated (z : ℂ) (x : Point 2) : Fin 3 → ℂ :=
  ![Complex.cosh z * ↑(x 0) + Complex.sinh z * ↑(x 1),
    Complex.sinh z * ↑(x 0) + Complex.cosh z * ↑(x 1), ↑(x 2)]

def exponent {n : ℕ} (z : ℂ) (p x : Config 2 n) : ℂ :=
  Complex.I * ∑ i, ∑ j, (p i j : ℂ) * rotated z (x i) j

def kernel {n : ℕ} (u : GNS.WedgeWord n) (z : ℂ) (p : Config 2 n) : ℂ :=
  ∫ x : Config 2 n, u.product x * Complex.exp (exponent z p x)

end UniqueCFT.Modular.Bisognano
end

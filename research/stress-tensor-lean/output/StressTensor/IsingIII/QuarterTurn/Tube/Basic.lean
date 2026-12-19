module

public import UniqueCFT.Field.Ordered.WedgeBoundary
public import UniqueCFT.Conformal.Modular.Bisognano.Frequency
public import OSReconstruction.Wightman.Reconstruction.WickRotation.RToEForwardTube

/-! The absolute forward tube and its point vectors in the given
magnetic GNS space. The flat Schwartz representative is fixed once for
all spectral pairings. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.QuarterTurn.Tube

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Modular
open QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open QFTInfra.WightmanAxiom (WightmanFamily)
open OSReconstruction
open scoped InnerProductSpace Topology

variable {n : ℕ}

/-- The imaginary part of each successive displacement is strictly future. -/
def Inside (Z : Fin n → Fin 3 → ℂ) : Prop :=
  flattenCLEquiv n 3 Z ∈ SCV.TubeDomain (ForwardConeFlat 2 n)

/-- Inverse Fourier transform of the fixed cone-cutoff plane wave. -/
def test (Z : Fin n → Fin 3 → ℂ) : Test 2 n :=
  Bisognano.physicalTest n (multiDimPsiZExt (ForwardConeFlat 2 n)
    (forwardConeFlat_isOpen 2 n) (forwardConeFlat_convex 2 n)
    (fun y hy t ht => forwardConeFlat_isCone 2 n t ht y hy)
    (rToEForwardConeFlat_salient n) (flattenCLEquiv n 3 Z))

/-- A point insertion in the original joint-vector realization. -/
def ket {A : Wick.Euclidean 2} {R : WightmanFamily 2} (P : Wick.Pair A R)
    (Z : Fin n → Fin 3 → ℂ) : GNS.space R :=
  P.joint n (test Z)

end StressTensor.IsingIII.QuarterTurn.Tube
end

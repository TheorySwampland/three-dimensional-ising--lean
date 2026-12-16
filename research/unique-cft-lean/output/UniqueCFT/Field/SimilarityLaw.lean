module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition

/-! The direct similarity part of scalar conformal covariance, including
improper orthogonal transformations. -/

@[expose] public section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory

/-- Similarities act on every separated n-point function with weight nΔ. -/
def SimilarityCovariant (Δ : ℝ) (K : CorrelationKernel) : Prop :=
  ∀ (n : ℕ) (x : Config 2 n), Function.Injective x →
    ∀ (Q : Matrix (Fin 3) (Fin 3) ℝ) (v : Point 2) (r : ℝ), Q.transpose * Q = 1 → 0 < r →
      K n (fun i => r • Q.mulVec (x i) + v) = r ^ (-(n : ℝ) * Δ) * K n x

end UniqueCFT

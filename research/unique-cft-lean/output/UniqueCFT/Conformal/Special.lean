module

public import UniqueCFT.Geometry.Special

/-! Special conformal transformations on Euclidean three-space.
The covariance assumption only uses paths whose denominators stay positive
at the prescribed finitely many insertions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory
open scoped BigOperators

/-- Covariance for the special conformal maps reached along a pole-free segment. -/
def SpecialCovariant (Δ : ℝ) (K : CorrelationKernel) : Prop :=
  ∀ (n : ℕ) (x : Config 2 n), Function.Injective x →
    ∀ b : Point 2, (∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → ∀ i, 0 < specialDenom (t • b) (x i)) →
      K n (fun i => specialMap b (x i)) = (∏ i, specialDenom b (x i) ^ Δ) * K n x

end UniqueCFT
end
